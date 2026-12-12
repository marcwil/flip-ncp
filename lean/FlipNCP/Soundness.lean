import FlipNCP.Arcs

/-!
# Statistical soundness (paper: `sec:soundness`, `thm:ncp`(ii))

Two results are taken as **explicit hypotheses** (`Prop`-valued definitions passed as
arguments), not as Lean `axiom`s, so nothing here can make Lean inconsistent:

* `AntiConcentration`: Chen et al. Lemma 2.1 (= Lemma A.1 of Etscheid–Röglin), paper
  `lem:anticonc`. For `r` linearly independent integer vectors and independent weights
  with densities `≤ φ`, `P[∀ t, ⟨r_t, W⟩ ∈ [0, ε]] ≤ (φ ε)^r`.
* `RankLemma a`: Chen et al. Lemma 3.1, paper `lem:rank`, with the absolute constant
  `a > 0` hidden in their `Ω(·)`.

From these we prove
* `prob_Q_le`: `P[Q] ≤ ∑_{ℓ=1}^{5n} (4n)^ℓ (φε)^{aℓ/√log n}` for every `ε` with `φε ≤ 1`
  (the paper's union bound, `eq:series`);
* `prob_Q_le_geom`: with `ε = 1/(φ n^{C√log n})` (paper: `sec:prelim-PQ`) this is
  `∑_{ℓ=1}^{5n} (4 n^{1-aC})^ℓ` (`eq:series-xi`);
* `soundness`: if `aC > 1` then `P[Q] → 0`, uniformly over graphs and weight laws (`thm:ncp`(ii)).

The weight model: `W e : Ω → ℝ` for `e ∈ E`, measurable, mutually independent, each with law
`≤ φ · Lebesgue` (i.e. density `≤ φ` a.e.). Support in `[-1,1]` is not needed for soundness.
-/

open Classical MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

namespace FlipNCP

variable {n : ℕ}

/-- The rank of the arc vectors of the arcs in `Qs` (Chen et al.'s `rank_B(Q)`). -/
def arcRank (G : SimpleGraph (Fin n)) (τ : Cut n) (B : List (Fin n)) (Qs : Finset (ℕ × ℕ)) :
    ℕ :=
  Module.finrank ℝ (Submodule.span ℝ
    (Set.range (fun α : Qs => fun e : G.edgeSet => (arcVec G τ B α.1 e : ℝ))))

/-- **Hypothesis: anti-concentration** (Chen et al., Lemma 2.1 / Corollary 2.1, p. 10;
paper `lem:anticonc`).
Proof sketch (paper, proof of `rem:shifted`): condition on all coordinates outside a nonsingular `r × r`
minor; its integer determinant has absolute value `≥ 1`, so the preimage of the box has
volume `≤ ε^r`, hence probability `≤ φ^r ε^r`. Proved as `antiConcentration` in
`FlipNCP/AntiConcentration.lean`. -/
def AntiConcentration : Prop :=
  ∀ (ι : Type) [Fintype ι] (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (W : ι → Ω → ℝ) (φ : ℝ), 0 < φ →
    (∀ i, Measurable (W i)) → iIndepFun W μ →
    (∀ i, μ.map (W i) ≤ ENNReal.ofReal φ • volume) →
    ∀ (κ : Type) [Fintype κ] (r : κ → ι → ℤ),
      LinearIndependent ℝ (fun t i => (r t i : ℝ)) →
      ∀ ε : ℝ, 0 < ε →
        μ {ω | ∀ t, ∑ i, (r t i : ℝ) * W i ω ∈ Set.Icc 0 ε} ≤
          ENNReal.ofReal ((φ * ε) ^ Fintype.card κ)

/-- **Hypothesis: Chen et al.'s rank lemma** (Lemma 3.1, p. 11; proved in their §4; paper
`lem:rank`), with explicit constant `a` for their `Ω(1/√log n)`.

For every nontrivial move sequence `H` of length `5n` and every starting cut `γ`, there are a
sequence `B` with `1 ≤ len B ≤ 5n`, a starting cut `τ`, and a set `Qs` of arcs of `B` with
`rank_B(Qs) ≥ a · len(B) / √log n`, such that every arc vector of `Qs` (w.r.t. `τ, B`) equals
some arc vector of `H` (w.r.t. `γ, H`) (vector preservation).

`1 ≤ len B` is implicit in Chen et al. (they divide by `len B`) and stated in the paper. -/
def RankLemma (a : ℝ) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (G : SimpleGraph (Fin n)) (γ : Cut n) (H : List (Fin n)),
    H.length = 5 * n → Nontrivial G γ H →
    ∃ (B : List (Fin n)) (τ : Cut n) (Qs : Finset (ℕ × ℕ)),
      1 ≤ B.length ∧ B.length ≤ 5 * n ∧ Qs ⊆ arcs B ∧
      a * B.length / Real.sqrt (Real.log n) ≤ arcRank G τ B Qs ∧
      ∀ α ∈ Qs, ∃ α' ∈ arcs H, arcVec G τ B α = arcVec G γ H α'

/-- Starting cut encoded by one sign per position of `b` (only active signs matter):
this is how the union bound counts `2^ℓ` sign assignments instead of `2^n` cuts. -/
def decodeCut {ℓ : ℕ} (b : Fin ℓ → Fin n) (κ : Fin ℓ → Bool) : Cut n :=
  fun v => if h : ∃ k, b k = v then κ h.choose else false

variable (G : SimpleGraph (Fin n))

/-- In an accepted block every arc form lies in `(0, ε]`. -/
lemma arc_form_mem_of_accepts {w : G.edgeSet → ℝ} {ε : ℝ} {σ₀ : Cut n} {vs : List (Fin n)}
    (hacc : Accepts G w ε σ₀ vs) {α : ℕ × ℕ} (hα : α ∈ arcs vs) :
    ∑ e : G.edgeSet, (arcVec G σ₀ vs α e : ℝ) * w e ∈ Set.Ioc 0 ε := by
  obtain ⟨hlen, himp, hsum⟩ := hacc
  have h := mem_arcs.mp hα
  rw [← gain_add_gain]
  have hi : α.1 < vs.length := h.lt_length
  have hj : α.2 < vs.length := h.2.1
  have gi := himp _ hi
  have gj := himp _ hj
  refine ⟨by linarith, le_trans ?_ hsum⟩
  rw [← Finset.sum_pair (f := fun i => gain G w σ₀ vs i) h.1.ne]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range, ← hlen]
    rcases hx with rfl | rfl <;> assumption
  · intro i hi _
    rw [Finset.mem_range, ← hlen] at hi
    exact (himp i hi).le

/-- The event for one description `(ℓ, b, κ, Qs)` in the union bound. -/
def descEvent {Ω : Type} (W : G.edgeSet → Ω → ℝ) (a ε : ℝ) (ℓ : ℕ) (b : Fin ℓ → Fin n)
    (κ : Fin ℓ → Bool) (Qs : Finset (ℕ × ℕ)) : Set Ω :=
  {ω | a * ℓ / Real.sqrt (Real.log n) ≤ arcRank G (decodeCut b κ) (List.ofFn b) Qs ∧
    ∀ α ∈ Qs, ∑ e : G.edgeSet, (arcVec G (decodeCut b κ) (List.ofFn b) α e : ℝ) * W e ω ∈
      Set.Icc 0 ε}

/-- Every accepted certificate is caught by some description (uses the rank lemma). -/
lemma Q_subset_union {a : ℝ} (hRank : RankLemma a) (hn : 2 ≤ n) {Ω : Type}
    (W : G.edgeSet → Ω → ℝ) {ε : ℝ} :
    {ω | Q G (fun e => W e ω) ε} ⊆
      ⋃ ℓ ∈ Finset.Icc 1 (5 * n), ⋃ b : Fin ℓ → Fin n, ⋃ κ : Fin ℓ → Bool,
        ⋃ Qs ∈ (arcs (List.ofFn b)).powerset, descEvent G W a ε ℓ b κ Qs := by
  intro ω hω
  obtain ⟨σ₀, vs, hacc⟩ := hω
  have harc := fun α (hα : α ∈ arcs vs) => arc_form_mem_of_accepts G hacc hα
  have hnt : Nontrivial G σ₀ vs := by
    intro α hα h0
    have := harc α hα
    simp [h0] at this
  obtain ⟨B, τ, Qs, hB1, hB5, hQs, hrank, hpres⟩ := hRank n hn G σ₀ vs hacc.1 hnt
  set b : Fin B.length → Fin n := B.get
  set κ : Fin B.length → Bool := fun k => τ (b k)
  have hB : List.ofFn b = B := List.ofFn_get B
  have hdec : ∀ z ∈ B, decodeCut b κ z = τ z := by
    intro z hz
    have h : ∃ k, b k = z := List.mem_iff_get.mp hz
    simp only [decodeCut, h, ↓reduceDIte, κ, h.choose_spec]
  have hvec : ∀ α ∈ Qs, arcVec G (decodeCut b κ) B α = arcVec G τ B α := by
    intro α hα
    obtain ⟨i, j⟩ := α
    exact arcVec_congr G (mem_arcs.mp (hQs hα)) hdec
  have hrank' : arcRank G (decodeCut b κ) B Qs = arcRank G τ B Qs := by
    have hfun : (fun α : Qs => fun e : G.edgeSet => (arcVec G (decodeCut b κ) B α.1 e : ℝ)) =
        (fun α : Qs => fun e : G.edgeSet => (arcVec G τ B α.1 e : ℝ)) := by
      funext α e; rw [hvec α.1 α.2]
    unfold arcRank
    rw [hfun]
  simp only [Set.mem_iUnion]
  refine ⟨B.length, Finset.mem_Icc.mpr ⟨hB1, hB5⟩, b, κ, Qs, ?_, ?_⟩
  · rw [hB]; exact Finset.mem_powerset.mpr hQs
  · simp only [descEvent, Set.mem_ofPred_eq, hB]
    refine ⟨hrank'.symm ▸ hrank, fun α hα => ?_⟩
    obtain ⟨α', hα', heq⟩ := hpres α hα
    rw [hvec α hα, heq]
    exact Set.Ioc_subset_Icc_self (harc α' hα')

/-- One description has probability at most `(φε)^{aℓ/√log n}` (uses anti-concentration). -/
lemma descEvent_le (hAC : AntiConcentration) {a : ℝ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : G.edgeSet → Ω → ℝ) {φ : ℝ} (hφ : 0 < φ)
    (hmeas : ∀ e, Measurable (W e)) (hind : iIndepFun W μ)
    (hdens : ∀ e, μ.map (W e) ≤ ENNReal.ofReal φ • volume) {ε : ℝ} (hε : 0 < ε)
    (hφε : φ * ε ≤ 1) (ℓ : ℕ) (b : Fin ℓ → Fin n) (κ : Fin ℓ → Bool) (Qs : Finset (ℕ × ℕ)) :
    μ (descEvent G W a ε ℓ b κ Qs) ≤
      ENNReal.ofReal ((φ * ε) ^ (a * ℓ / Real.sqrt (Real.log n))) := by
  set τ := decodeCut b κ
  set B := List.ofFn b
  by_cases hr : a * ℓ / Real.sqrt (Real.log n) ≤ arcRank G τ B Qs
  swap
  · have : descEvent G W a ε ℓ b κ Qs = ∅ := by
      ext ω; simp [descEvent, τ, B, hr]
    rw [this, measure_empty]; exact zero_le
  let v : Qs → G.edgeSet → ℝ := fun α e => (arcVec G τ B α.1 e : ℝ)
  obtain ⟨ι', f, hf, hspan, hli⟩ := exists_linearIndependent' ℝ v
  have : Finite ι' := Finite.of_injective f hf
  let _ : Fintype ι' := Fintype.ofFinite ι'
  let r : ι' → G.edgeSet → ℤ := fun t => arcVec G τ B (f t).1
  have hcard : Fintype.card ι' = arcRank G τ B Qs := by
    rw [← finrank_span_eq_card hli, hspan]; rfl
  have hsub : descEvent G W a ε ℓ b κ Qs ⊆
      {ω | ∀ t, ∑ i, (r t i : ℝ) * W i ω ∈ Set.Icc 0 ε} := by
    intro ω hω t
    exact hω.2 _ (f t).2
  have hφε0 : 0 < φ * ε := mul_pos hφ hε
  calc μ (descEvent G W a ε ℓ b κ Qs)
      ≤ μ {ω | ∀ t, ∑ i, (r t i : ℝ) * W i ω ∈ Set.Icc 0 ε} := measure_mono hsub
    _ ≤ ENNReal.ofReal ((φ * ε) ^ Fintype.card ι') :=
        hAC G.edgeSet Ω μ W φ hφ hmeas hind hdens ι' r hli ε hε
    _ ≤ ENNReal.ofReal ((φ * ε) ^ (a * ℓ / Real.sqrt (Real.log n))) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_ge hφε0 hφε
        rw [hcard]; exact hr

/-- **Union bound** (paper: `eq:series`):
`P[Q] ≤ ∑_{ℓ=1}^{5n} (4n)^ℓ (φε)^{aℓ/√log n}` whenever `0 < ε` and `φ ε ≤ 1`. -/
theorem prob_Q_le (hAC : AntiConcentration) {a : ℝ} (hRank : RankLemma a) (hn : 2 ≤ n)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : G.edgeSet → Ω → ℝ) {φ : ℝ} (hφ : 0 < φ) (hmeas : ∀ e, Measurable (W e))
    (hind : iIndepFun W μ) (hdens : ∀ e, μ.map (W e) ≤ ENNReal.ofReal φ • volume)
    {ε : ℝ} (hε : 0 < ε) (hφε : φ * ε ≤ 1) :
    μ {ω | Q G (fun e => W e ω) ε} ≤
      ENNReal.ofReal (∑ ℓ ∈ Finset.Icc 1 (5 * n),
        (4 * n : ℝ) ^ ℓ * (φ * ε) ^ (a * ℓ / Real.sqrt (Real.log n))) := by
  set x : ℕ → ℝ := fun ℓ => (φ * ε) ^ (a * ℓ / Real.sqrt (Real.log n)) with hx
  have hx0 : ∀ ℓ, 0 ≤ x ℓ := fun ℓ => Real.rpow_nonneg (mul_pos hφ hε).le _
  refine (measure_mono (Q_subset_union G hRank hn W)).trans ?_
  refine (measure_biUnion_finset_le _ _).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun ℓ _ => mul_nonneg (by positivity) (hx0 ℓ))]
  apply Finset.sum_le_sum
  intro ℓ _
  calc μ (⋃ b : Fin ℓ → Fin n, ⋃ κ : Fin ℓ → Bool,
          ⋃ Qs ∈ (arcs (List.ofFn b)).powerset, descEvent G W a ε ℓ b κ Qs)
      ≤ ∑ b : Fin ℓ → Fin n, ∑ κ : Fin ℓ → Bool,
          ∑ Qs ∈ (arcs (List.ofFn b)).powerset, μ (descEvent G W a ε ℓ b κ Qs) := by
        refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun κ _ => ?_)
        exact measure_biUnion_finset_le _ _
    _ ≤ ∑ _b : Fin ℓ → Fin n, ∑ _κ : Fin ℓ → Bool, (2 : ENNReal) ^ ℓ * ENNReal.ofReal (x ℓ) := by
        refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun κ _ => ?_
        calc ∑ Qs ∈ (arcs (List.ofFn b)).powerset, μ (descEvent G W a ε ℓ b κ Qs)
            ≤ ∑ _Qs ∈ (arcs (List.ofFn b)).powerset, ENNReal.ofReal (x ℓ) :=
              Finset.sum_le_sum fun Qs _ =>
                descEvent_le G hAC μ W hφ hmeas hind hdens hε hφε ℓ b κ Qs
          _ = (2 : ENNReal) ^ (arcs (List.ofFn b)).card * ENNReal.ofReal (x ℓ) := by
              rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]; push_cast; rfl
          _ ≤ (2 : ENNReal) ^ ℓ * ENNReal.ofReal (x ℓ) := by
              gcongr
              · exact one_le_two
              · simpa using card_arcs_le (List.ofFn b)
    _ = ENNReal.ofReal ((4 * n : ℝ) ^ ℓ * x ℓ) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
          Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
          nsmul_eq_mul, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by positivity)]
        have h4 : ENNReal.ofReal (4 * n : ℝ) = 4 * (n : ENNReal) := by
          rw [show (4 * n : ℝ) = ((4 * n : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
          push_cast; ring
        rw [h4, mul_pow, show (4 : ENNReal) = 2 * 2 by norm_num, mul_pow]
        simp only [Fintype.card_fin]
        push_cast; ring

/-- The tolerance `ε` of the paper (`sec:prelim-PQ`): `ε = 1 / (φ n^{C √log n})`. -/
def tolerance (n : ℕ) (φ C : ℝ) : ℝ := 1 / (φ * (n : ℝ) ^ (C * Real.sqrt (Real.log n)))

lemma phi_mul_tolerance {φ : ℝ} (hφ : 0 < φ) (n : ℕ) (C : ℝ) :
    φ * tolerance n φ C = (n : ℝ) ^ (-(C * Real.sqrt (Real.log n))) := by
  unfold tolerance
  rw [Real.rpow_neg (Nat.cast_nonneg n)]
  field_simp

/-- **Paper `eq:series-xi`**: with the tolerance `ε` of `sec:prelim-PQ`,
`P[Q] ≤ ∑_{ℓ=1}^{5n} (4 n^{1-aC})^ℓ`. -/
theorem prob_Q_le_geom (hAC : AntiConcentration) {a : ℝ} (hRank : RankLemma a) (hn : 2 ≤ n)
    {C : ℝ} (hC : 0 ≤ C)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : G.edgeSet → Ω → ℝ) {φ : ℝ} (hφ : 0 < φ) (hmeas : ∀ e, Measurable (W e))
    (hind : iIndepFun W μ) (hdens : ∀ e, μ.map (W e) ≤ ENNReal.ofReal φ • volume) :
    μ {ω | Q G (fun e => W e ω) (tolerance n φ C)} ≤
      ENNReal.ofReal (∑ ℓ ∈ Finset.Icc 1 (5 * n), (4 * (n : ℝ) ^ (1 - a * C)) ^ ℓ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hs : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr hlog
  have hpe := phi_mul_tolerance hφ n C
  have hε : 0 < tolerance n φ C := by
    unfold tolerance; have := Real.rpow_pos_of_pos hn0 (C * Real.sqrt (Real.log n)); positivity
  have hφε : φ * tolerance n φ C ≤ 1 := by
    rw [hpe]; exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by nlinarith)
  refine (prob_Q_le G hAC hRank hn μ W hφ hmeas hind hdens hε hφε).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [hpe, ← Real.rpow_mul hn0.le, mul_pow, mul_pow, mul_assoc]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le,
    ← Real.rpow_add hn0]
  congr 1
  field_simp
  ring

lemma sum_Icc_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (K : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 K, q ^ ℓ ≤ 2 * q := by
  rw [← Finset.Ico_add_one_right_eq_Icc]
  refine (geom_sum_Ico_le_of_lt_one hq0 (by linarith)).trans ?_
  rw [pow_one, div_le_iff₀ (by linarith)]
  nlinarith

/-- **Statistical soundness** (paper: `thm:ncp`(ii)). Assume anti-concentration and the rank lemma with
constant `a > 0`, and let `aC > 1`. Then `P[Q(G,W)] → 0` as `n → ∞` for the tolerance
`ε = 1/(φ n^{C√log n})`, uniformly over graphs on `n` vertices, `φ > 0`, and independent
weights with densities `≤ φ`. -/
theorem soundness (hAC : AntiConcentration) {a : ℝ} (ha : 0 < a) (hRank : RankLemma a)
    {C : ℝ} (hC : 1 < a * C) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n)) (Ω : Type) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (W : G.edgeSet → Ω → ℝ) (φ : ℝ), 0 < φ →
      (∀ e, Measurable (W e)) → iIndepFun W μ →
      (∀ e, μ.map (W e) ≤ ENNReal.ofReal φ • volume) →
      μ {ω | Q G (fun e => W e ω) (tolerance n φ C)} ≤ ENNReal.ofReal δ := by
  have hC0 : 0 ≤ C := by
    by_contra h; push Not at h; nlinarith
  -- `q n = 4 n^{1-aC} → 0`
  have htend : Tendsto (fun n : ℕ => 4 * (n : ℝ) ^ (1 - a * C)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < a * C - 1 by linarith)).comp
      tendsto_natCast_atTop_atTop
    have := h.const_mul 4
    simp only [mul_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp, neg_sub]
  have hev : ∀ᶠ n : ℕ in atTop, 4 * (n : ℝ) ^ (1 - a * C) < min (1 / 2) (δ / 2) :=
    (tendsto_order.1 htend).2 _ (lt_min (by norm_num) (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 2))
  refine ⟨N, fun n hn G Ω _ μ _ W φ hφ hmeas hind hdens => ?_⟩
  obtain ⟨hq, hn2⟩ := hN n hn
  refine (prob_Q_le_geom G hAC hRank hn2 hC0 μ W hφ hmeas hind hdens).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hq0 : 0 ≤ 4 * (n : ℝ) ^ (1 - a * C) := by positivity
  refine (sum_Icc_pow_le hq0 (hq.le.trans (min_le_left _ _)) _).trans ?_
  have := hq.le.trans (min_le_right _ _)
  linarith

end FlipNCP
