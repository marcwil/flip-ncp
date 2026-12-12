import FlipNCP.AntiConcentration
import FlipNCP.PBounds.Deterministic

/-!
# Lower bounds on `Pr[P]`: runs along an independent set
(paper: `prop:indep-runs`, `cor:general-lower`)

The gain of flipping `v` depends only on the sides of `v` and of its neighbours
(`gain_flip_congr`). So the vertices of an independent set can be flipped one after the other,
each with the gain it has at the start.

* `improving_of_indep`: if `vs` is duplicate-free and independent and every single flip `v ∈ vs`
  improves `σ₀`, then `vs` is an improving run from `σ₀`.
* `P_of_indep`: if moreover the weighted degree `∑_{e ∋ v} w_e` of every `v ∈ vs` is nonzero,
  then `P(G, w, |vs|)`.
* `ae_P_of_indep`, `prob_P_of_indep_eq_one`: for independent weights with densities `≤ φ` and an
  independent set `vs` of non-isolated vertices, `Pr[P(G, W, T)] = 1` for every `T ≤ |vs|`.
* `ae_P_one`: `Pr[P(G, W, 1)] = 1` as soon as `G` has an edge.

No support assumption on the weights is needed.
-/

open Classical MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

namespace FlipNCP

variable {n : ℕ} {G : SimpleGraph (Fin n)}

lemma flipAt_apply (σ : Cut n) (v x : Fin n) :
    flipAt σ v x = if x = v then !σ v else σ x := by
  by_cases h : x = v
  · subst h; simp
  · simp [flipAt_of_ne σ h, h]

lemma flipAt_flipAt (σ : Cut n) (v : Fin n) : flipAt (flipAt σ v) v = σ := by
  funext x
  by_cases h : x = v
  · subst h; simp
  · simp [flipAt_of_ne _ h]

/-- The gain of flipping `v` depends only on the sides of `v` and of its neighbours. -/
lemma gain_flip_congr (w : G.edgeSet → ℝ) {σ σ' : Cut n} {v : Fin n} (hv : σ v = σ' v)
    (hN : ∀ u, G.Adj v u → σ u = σ' u) :
    cutWeight G w (flipAt σ v) - cutWeight G w σ =
      cutWeight G w (flipAt σ' v) - cutWeight G w σ' := by
  unfold cutWeight
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  obtain ⟨z, hz⟩ := e
  induction z using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := by simpa using hz
    simp only [cutInd_mk, flipAt_apply]
    by_cases ha : a = v
    · subst ha
      have hb : b ≠ a := hab.ne'
      simp [hb, hv, hN b hab]
    · by_cases hb : b = v
      · subst hb
        simp [ha, hv, hN a hab.symm]
      · simp [ha, hb]

lemma foldl_flipAt_of_not_mem (l : List (Fin n)) (σ : Cut n) {u : Fin n} (hu : u ∉ l) :
    l.foldl flipAt σ u = σ u := by
  induction l generalizing σ with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at hu
    rw [List.foldl_cons, ih _ hu.2, flipAt_of_ne σ hu.1]

/-- A vertex that has not moved yet is on its initial side. -/
lemma cutAt_of_not_mem (σ₀ : Cut n) (vs : List (Fin n)) (k : ℕ) {u : Fin n}
    (hu : u ∉ vs.take k) : cutAt σ₀ vs k u = σ₀ u :=
  foldl_flipAt_of_not_mem _ _ hu

/-- **Runs along an independent set.** If `vs` has no repetition, no two vertices of `vs` are
adjacent, and each single flip `v ∈ vs` improves `σ₀`, then `vs` is an improving run from
`σ₀`. -/
theorem improving_of_indep (w : G.edgeSet → ℝ) {σ₀ : Cut n} {vs : List (Fin n)}
    (hnd : vs.Nodup) (hind : ∀ u ∈ vs, ∀ v ∈ vs, ¬ G.Adj u v)
    (hpos : ∀ v ∈ vs, cutWeight G w σ₀ < cutWeight G w (flipAt σ₀ v)) :
    Improving G w σ₀ vs := by
  intro i hi
  unfold gain
  have hmem : vs[i] ∈ vs := List.getElem_mem hi
  rw [cutAt_succ _ _ hi, gain_flip_congr w (σ' := σ₀) ?_ ?_]
  · exact sub_pos.mpr (hpos _ hmem)
  · apply cutAt_of_not_mem
    intro hin
    obtain ⟨j, hj, hji⟩ := List.mem_take_iff_getElem.mp hin
    have hj' : j < i := (lt_min_iff.mp hj).1
    have := (hnd.getElem_inj_iff).mp hji
    omega
  · intro u hu
    apply cutAt_of_not_mem
    intro hin
    exact hind _ hmem u (List.mem_of_mem_take hin) hu

lemma cutWeight_bot (w : G.edgeSet → ℝ) : cutWeight G w (fun _ => false) = 0 := by
  unfold cutWeight
  refine Finset.sum_eq_zero fun e _ => ?_
  obtain ⟨z, hz⟩ := e
  induction z using Sym2.ind with
  | _ a b => simp

/-- **Deterministic lower bound.** Let `vs` be a duplicate-free independent list of vertices
whose weighted degrees `∑_{e ∋ v} w_e = F_w(flip of the all-false cut at v)` are all nonzero.
Then `P(G, w, |vs|)`. -/
theorem P_of_indep (w : G.edgeSet → ℝ) {vs : List (Fin n)}
    (hnd : vs.Nodup) (hind : ∀ u ∈ vs, ∀ v ∈ vs, ¬ G.Adj u v)
    (hne : ∀ v ∈ vs, cutWeight G w (flipAt (fun _ => false) v) ≠ 0) : P G w vs.length := by
  let σ₀ : Cut n := fun v => decide (v ∈ vs ∧ cutWeight G w (flipAt (fun _ => false) v) < 0)
  refine ⟨σ₀, vs, le_rfl, improving_of_indep w hnd hind fun v hv => ?_⟩
  have hNb : ∀ u, G.Adj v u → σ₀ u = false := fun u hu => by
    have : u ∉ vs := fun h => hind v hv u h hu
    simp [σ₀, this]
  rw [← sub_pos]
  rcases lt_or_gt_of_ne (hne v hv) with hlt | hgt
  · have hσv : σ₀ v = true := by simp [σ₀, hv, hlt]
    rw [gain_flip_congr w (σ' := flipAt (fun _ => false) v) (by simp [hσv])
      (fun u hu => by rw [hNb u hu, flipAt_of_ne _ hu.ne']), flipAt_flipAt, cutWeight_bot]
    linarith
  · have hσv : σ₀ v = false := by
      simp only [σ₀, decide_eq_false_iff_not, not_and, not_lt]
      exact fun _ => hgt.le
    rw [gain_flip_congr w (σ' := fun _ => false) hσv (fun u hu => hNb u hu), cutWeight_bot]
    linarith

/-! ### Probability one -/

/-- For a probability measure, an almost sure event has (outer) probability `1`. -/
lemma prob_eq_one_of_ae {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p : Ω → Prop} (h : ∀ᵐ ω ∂μ, p ω) : μ {ω | p ω} = 1 := by
  apply le_antisymm prob_le_one
  have h0 : μ {ω | ¬ p ω} = 0 := ae_iff.mp h
  calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
    _ ≤ μ ({ω | p ω} ∪ {ω | ¬ p ω}) :=
        measure_mono fun ω _ => by by_cases hp : p ω <;> simp [hp]
    _ ≤ μ {ω | p ω} + μ {ω | ¬ p ω} := measure_union_le _ _
    _ = μ {ω | p ω} := by rw [h0, add_zero]

/-- The weighted degree of a non-isolated vertex is almost surely nonzero. -/
lemma prob_flip_bot_eq_zero {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : G.edgeSet → Ω → ℝ) {φ : ℝ} (hφ : 0 < φ)
    (hmeas : ∀ e, Measurable (W e)) (hind : iIndepFun W μ)
    (hdens : ∀ e, μ.map (W e) ≤ ENNReal.ofReal φ • volume) {v u : Fin n} (hvu : G.Adj v u) :
    μ {ω | cutWeight G (fun e => W e ω) (flipAt (fun _ => false) v) = 0} = 0 := by
  set σ : Cut n := flipAt (fun _ => false) v with hσ
  have hlin : LinearIndependent ℝ
      (fun (_ : Unit) (e : G.edgeSet) => ((cutInd σ e.1 : ℤ) : ℝ)) := by
    rw [linearIndependent_unique_iff]
    intro h0
    have := congrFun h0 ⟨s(v, u), by simpa using hvu⟩
    simp [σ, flipAt_apply, hvu.ne'] at this
  have hbound : ∀ ε : ℝ, ε ∈ Set.Ioi (0 : ℝ) →
      μ {ω | cutWeight G (fun e => W e ω) σ = 0} ≤ ENNReal.ofReal (φ * ε) := by
    intro ε hε
    have h := antiConcentration G.edgeSet Ω μ W φ hφ hmeas hind hdens Unit
      (fun _ e => cutInd σ e.1) hlin ε hε
    refine (measure_mono ?_).trans (h.trans (by simp))
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro _
    have : ∑ i : G.edgeSet, ((cutInd σ i.1 : ℤ) : ℝ) * W i ω =
        cutWeight G (fun e => W e ω) σ := by
      unfold cutWeight; exact Finset.sum_congr rfl fun e _ => mul_comm _ _
    rw [this, hω]
    exact ⟨le_rfl, (Set.mem_Ioi.mp hε).le⟩
  have ht : Tendsto (fun ε : ℝ => ENNReal.ofReal (φ * ε)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal (φ * ε)) (𝓝 0)
        (𝓝 (ENNReal.ofReal (φ * 0))) :=
      (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto 0
    simpa using h1.mono_left nhdsWithin_le_nhds
  exact le_antisymm (ge_of_tendsto ht (eventually_nhdsWithin_of_forall hbound)) zero_le

/-- **Lower bound, almost surely.** For independent weights with densities `≤ φ`, and a
duplicate-free independent list `vs` of non-isolated vertices: almost surely `P(G, W, T)` for
every `T ≤ |vs|`. -/
theorem ae_P_of_indep {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : G.edgeSet → Ω → ℝ) {φ : ℝ} (hφ : 0 < φ) (hmeas : ∀ e, Measurable (W e))
    (hind : iIndepFun W μ) (hdens : ∀ e, μ.map (W e) ≤ ENNReal.ofReal φ • volume)
    {vs : List (Fin n)} (hnd : vs.Nodup) (hindep : ∀ u ∈ vs, ∀ v ∈ vs, ¬ G.Adj u v)
    (hdeg : ∀ v ∈ vs, ∃ u, G.Adj v u) {T : ℕ} (hT : T ≤ vs.length) :
    ∀ᵐ ω ∂μ, P G (fun e => W e ω) T := by
  have h : ∀ᵐ ω ∂μ, ∀ v : Fin n, v ∈ vs →
      cutWeight G (fun e => W e ω) (flipAt (fun _ => false) v) ≠ 0 := by
    rw [ae_all_iff]
    intro v
    by_cases hv : v ∈ vs
    · obtain ⟨u, hu⟩ := hdeg v hv
      have := prob_flip_bot_eq_zero μ W hφ hmeas hind hdens hu
      rw [ae_iff]
      simpa [hv] using this
    · exact Filter.Eventually.of_forall fun ω h => absurd h hv
  exact h.mono fun ω hω => (P_of_indep _ hnd hindep hω).mono hT

/-- **`Pr[P(G, W, T)] = 1` for `T ≤ |vs|`**, `vs` an independent set of non-isolated
vertices. -/
theorem prob_P_of_indep_eq_one {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : G.edgeSet → Ω → ℝ) {φ : ℝ} (hφ : 0 < φ)
    (hmeas : ∀ e, Measurable (W e)) (hind : iIndepFun W μ)
    (hdens : ∀ e, μ.map (W e) ≤ ENNReal.ofReal φ • volume)
    {vs : List (Fin n)} (hnd : vs.Nodup) (hindep : ∀ u ∈ vs, ∀ v ∈ vs, ¬ G.Adj u v)
    (hdeg : ∀ v ∈ vs, ∃ u, G.Adj v u) {T : ℕ} (hT : T ≤ vs.length) :
    μ {ω | P G (fun e => W e ω) T} = 1 :=
  prob_eq_one_of_ae μ (ae_P_of_indep μ W hφ hmeas hind hdens hnd hindep hdeg hT)

/-- If `G` has an edge then almost surely some flip improves some cut: `Pr[P(G, W, 1)] = 1`. -/
theorem ae_P_one {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : G.edgeSet → Ω → ℝ) {φ : ℝ} (hφ : 0 < φ) (hmeas : ∀ e, Measurable (W e))
    (hind : iIndepFun W μ) (hdens : ∀ e, μ.map (W e) ≤ ENNReal.ofReal φ • volume)
    {v u : Fin n} (hvu : G.Adj v u) : ∀ᵐ ω ∂μ, P G (fun e => W e ω) 1 :=
  ae_P_of_indep μ W hφ hmeas hind hdens (vs := [v]) (List.nodup_singleton v)
    (by simp) (by simpa using ⟨u, hvu⟩) (by simp)

end FlipNCP
