import FlipNCP.Certificate
import FlipNCP.Hardness.TheoremC

/-!
# Bridge to the paper's model: `lam ≥ T ↔ FlipNCP.P`

A well-formed cut field instance `F` (integer `J`, symmetric, zero diagonal, `h = 0`) on
`Fin n` gives an instance of `FlipNCP/Basic.lean`:
* the graph `cutGraph F` is the support of `J` (pairs `u ≠ v` with `J_{uv} ≠ 0`; edges of
  weight `0` are dropped);
* the weights are `cutWeights F e = -J_{uv}/W` for `e = s(u,v)`, with `W = max |J|`
  (`maxW`; if `J ≡ 0` the graph has no edges). They lie in `[-1,1]` (`abs_cutWeights_le`).

Flipping `v` from the cut `σ` (`true`/`false` are the two sides in both models) changes the cut
weight by `-σ_vφ_v/W` (`cutWeight_flip`), so the strictly improving moves of the two models
coincide (`improving_iff_isRun`), and `T ≤ Λ_any(F) ↔ P(G_F, w_F, T)` for every `T`
(`bridge`). `Field.relabel` transports an instance on any finite type to `Fin n`
(`bridge_equiv`). `theoremC_P` and `theoremD_P` restate Theorems C and D for `P`.
-/

set_option linter.unusedSectionVars false

open Classical Finset

noncomputable section

namespace FlipNCP.Hardness

variable {n : ℕ}

/-- The support graph of `J`. -/
def cutGraph (F : Field (Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => F.J u v ≠ 0

/-- `W = max_{u,v} |J_{uv}|`. -/
def maxW (F : Field (Fin n)) : ℕ := univ.sup fun p : Fin n × Fin n => (F.J p.1 p.2).natAbs

/-- The (symmetrised) real weight of the pair `u, v`: `-(J_{uv} + J_{vu}) / 2W`. -/
def wf (F : Field (Fin n)) (u v : Fin n) : ℝ := -((F.J u v + F.J v u : ℤ) : ℝ) / (2 * maxW F)

lemma wf_comm (F : Field (Fin n)) (u v : Fin n) : wf F u v = wf F v u := by
  unfold wf; rw [add_comm]

/-- The weights `w_F` on the edges of `cutGraph F`. -/
def cutWeights (F : Field (Fin n)) : (cutGraph F).edgeSet → ℝ :=
  fun e => Sym2.lift ⟨wf F, wf_comm F⟩ e.1

lemma abs_J_le (F : Field (Fin n)) (u v : Fin n) : |(F.J u v : ℝ)| ≤ maxW F := by
  have : (F.J u v).natAbs ≤ maxW F :=
    Finset.le_sup (f := fun p : Fin n × Fin n => (F.J p.1 p.2).natAbs) (mem_univ (u, v))
  rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast this

/-- The weights lie in `[-1, 1]`. -/
lemma abs_cutWeights_le (F : Field (Fin n)) (e : (cutGraph F).edgeSet) :
    |cutWeights F e| ≤ 1 := by
  obtain ⟨z, hz⟩ := e
  induction z using Sym2.ind with
  | _ u v =>
    simp only [cutWeights, Sym2.lift_mk, wf]
    have h1 := abs_J_le F u v
    have h2 := abs_J_le F v u
    rcases (Nat.cast_nonneg (maxW F) : (0 : ℝ) ≤ maxW F).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * maxW F), div_le_one (by positivity)]
      push_cast
      calc |(F.J u v : ℝ) + F.J v u| ≤ |(F.J u v : ℝ)| + |(F.J v u : ℝ)| := abs_add_le _ _
        _ ≤ 2 * maxW F := by linarith

lemma cutInd_flip_sub (σ : FlipNCP.Cut n) {v u : Fin n} (huv : u ≠ v) :
    (FlipNCP.cutInd (FlipNCP.flipAt σ v) s(v, u) - FlipNCP.cutInd σ s(v, u) : ℤ) =
      sgn (σ v) * sgn (σ u) := by
  simp only [FlipNCP.cutInd_mk, FlipNCP.flipAt_self, FlipNCP.flipAt_of_ne σ huv]
  cases σ v <;> cases σ u <;> decide

lemma cutInd_flip_of_not_mem (σ : FlipNCP.Cut n) {v a b : Fin n} (ha : a ≠ v) (hb : b ≠ v) :
    FlipNCP.cutInd (FlipNCP.flipAt σ v) s(a, b) = FlipNCP.cutInd σ s(a, b) := by
  simp [FlipNCP.cutInd_mk, FlipNCP.flipAt_of_ne σ ha, FlipNCP.flipAt_of_ne σ hb]

variable (F : Field (Fin n)) (hF : F.Wf) (hcut : ∀ v, F.h v = 0)
include hF hcut

omit hcut in
lemma edge_term (σ : FlipNCP.Cut n) {v u : Fin n} (huv : u ≠ v) (h : s(v, u) ∈ (cutGraph F).edgeSet) :
    cutWeights F ⟨s(v, u), h⟩ * (FlipNCP.cutInd (FlipNCP.flipAt σ v) s(v, u) : ℝ) -
        cutWeights F ⟨s(v, u), h⟩ * (FlipNCP.cutInd σ s(v, u) : ℝ) =
      wf F v u * (sgn (σ v) * sgn (σ u)) := by
  simp only [cutWeights, Sym2.lift_mk]
  rw [← mul_sub]; congr 1
  exact_mod_cast (cutInd_flip_sub σ huv)


/-- Flipping `v` changes the cut weight by `∑_u w_{vu} σ_vσ_u`. -/
lemma cutWeight_flip_sum (σ : FlipNCP.Cut n) (v : Fin n) :
    FlipNCP.cutWeight (cutGraph F) (cutWeights F) (FlipNCP.flipAt σ v) -
        FlipNCP.cutWeight (cutGraph F) (cutWeights F) σ =
      ∑ u, wf F v u * (sgn (σ v) * sgn (σ u)) := by
  unfold FlipNCP.cutWeight
  rw [← Finset.sum_sub_distrib]
  symm
  refine Finset.sum_bij_ne_zero (fun u _ hne => ⟨s(v, u), ?_⟩) (fun _ _ _ => mem_univ _)
    ?_ ?_ ?_
  · -- `s(v,u)` is an edge
    have hw : wf F v u ≠ 0 := left_ne_zero_of_mul hne
    simp only [wf, ne_eq, div_eq_zero_iff, neg_eq_zero, Int.cast_eq_zero, not_or] at hw
    show (cutGraph F).Adj v u
    simp only [cutGraph, SimpleGraph.fromRel_adj]
    refine ⟨fun e => hw.1 (by subst e; rw [hF.2]; rfl), ?_⟩
    by_contra h; push_neg at h; exact hw.1 (by rw [h.1, h.2]; rfl)
  · intro u₁ _ _ u₂ _ _ he
    have := congrArg Subtype.val he
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at this
    rcases this with ⟨-, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  · rintro ⟨z, hz⟩ _ hne
    induction z using Sym2.ind with
    | _ a b =>
      have hab : (cutGraph F).Adj a b := hz
      simp only [cutGraph, SimpleGraph.fromRel_adj] at hab
      by_cases ha : a = v
      · subst ha
        refine ⟨b, mem_univ _, fun h => hne ?_, rfl⟩
        show _ = (0 : ℝ)
        rw [edge_term F hF σ (Ne.symm hab.1) hz]; exact h
      · by_cases hb : b = v
        · subst hb
          have hz' : s(b, a) ∈ (cutGraph F).edgeSet := by rw [Sym2.eq_swap]; exact hz
          have he : (⟨s(a, b), hz⟩ : (cutGraph F).edgeSet) = ⟨s(b, a), hz'⟩ :=
            Subtype.ext Sym2.eq_swap
          refine ⟨a, mem_univ _, fun h => hne ?_, he.symm⟩
          rw [he]; show _ = (0 : ℝ)
          rw [edge_term F hF σ ha hz']; exact h
        · exact absurd (by simp only; rw [cutInd_flip_of_not_mem σ ha hb]; ring) hne
  · intro u _ hne
    have huv : u ≠ v := by
      rintro rfl
      apply hne; simp [wf, hF.2]
    exact (edge_term F hF σ huv _).symm

/-- Flipping `v` changes the cut weight by `-σ_vφ_v / W`. -/
lemma cutWeight_flip (σ : FlipNCP.Cut n) (v : Fin n) :
    FlipNCP.cutWeight (cutGraph F) (cutWeights F) (FlipNCP.flipAt σ v) -
        FlipNCP.cutWeight (cutGraph F) (cutWeights F) σ =
      -(1 / (maxW F : ℝ)) * (sgn (σ v) * F.phi σ v) := by
  rw [cutWeight_flip_sum F hF hcut]
  have key : ∀ u, wf F v u * (sgn (σ v) * sgn (σ u)) =
      -(1 / (maxW F : ℝ)) * (sgn (σ v) * (F.J u v * sgn (σ u))) := by
    intro u; unfold wf; rw [hF.1 v u]; push_cast; ring
  simp only [key, ← Finset.mul_sum]
  unfold Field.phi; rw [hcut]; push_cast; ring

/-- The strictly improving moves of the two models coincide. -/
lemma flip_improving_iff (σ : FlipNCP.Cut n) (v : Fin n) :
    0 < FlipNCP.cutWeight (cutGraph F) (cutWeights F) (FlipNCP.flipAt σ v) -
        FlipNCP.cutWeight (cutGraph F) (cutWeights F) σ ↔ F.sys σ v := by
  rw [cutWeight_flip F hF hcut]
  unfold Field.sys
  rcases (Nat.cast_nonneg (maxW F) : (0 : ℝ) ≤ maxW F).eq_or_lt with h | h
  · have hJ : ∀ u, F.J u v = 0 := fun u => by
      have := abs_J_le F u v; rw [← h] at this
      exact_mod_cast abs_nonpos_iff.mp this
    have : F.phi σ v = 0 := by unfold Field.phi; simp [hJ, hcut]
    rw [← h, this]; simp
  · constructor
    · intro hp
      have : (sgn (σ v) * F.phi σ v : ℝ) < 0 := by
        by_contra hc; push_neg at hc
        have : 0 ≤ 1 / (maxW F : ℝ) * (sgn (σ v) * F.phi σ v) := by positivity
        linarith
      exact_mod_cast this
    · intro hs
      have : (sgn (σ v) * F.phi σ v : ℝ) < 0 := by exact_mod_cast hs
      have : 0 < 1 / (maxW F : ℝ) := by positivity
      nlinarith

end FlipNCP.Hardness

namespace FlipNCP.Hardness

lemma isRun_iff_getElem {V : Type*} [DecidableEq V] (R : FlipSys V) :
    ∀ (σ : Spin V) (vs : List V),
      IsRun R σ vs ↔ ∀ i (h : i < vs.length), R (final σ (vs.take i)) vs[i]
  | σ, [] => by simp
  | σ, v :: vs => by
    rw [isRun_cons, isRun_iff_getElem R (flip σ v) vs]
    constructor
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero => exact h0
      | succ i => exact h i (by simpa using hi)
    · intro h
      exact ⟨h 0 (by simp), fun i hi => h (i + 1) (by simpa using hi)⟩

variable {n : ℕ} (F : Field (Fin n)) (hF : F.Wf) (hcut : ∀ v, F.h v = 0)
include hF hcut

lemma cutAt_eq_final (σ₀ : FlipNCP.Cut n) (vs : List (Fin n)) (i : ℕ) :
    FlipNCP.cutAt σ₀ vs i = final σ₀ (vs.take i) := rfl

/-- Improving executions of `(G_F, w_F)` are exactly the improving runs of `F`. -/
lemma improving_iff_isRun (σ₀ : FlipNCP.Cut n) (vs : List (Fin n)) :
    FlipNCP.Improving (cutGraph F) (cutWeights F) σ₀ vs ↔ IsRun F.sys σ₀ vs := by
  rw [isRun_iff_getElem]
  unfold FlipNCP.Improving FlipNCP.gain
  constructor
  · intro h i hi
    have := h i hi
    rw [FlipNCP.cutAt_succ _ _ hi, flip_improving_iff F hF hcut] at this
    exact this
  · intro h i hi
    rw [FlipNCP.cutAt_succ _ _ hi, flip_improving_iff F hF hcut]
    exact h i hi

/-- **Bridge.** For a well-formed cut field instance on `Fin n` and every `T`:
`T ≤ Λ_any(F)` iff `P(G_F, w_F, T)`. -/
theorem bridge (T : ℕ) : T ≤ lam F.sys ↔ FlipNCP.P (cutGraph F) (cutWeights F) T := by
  rw [le_lam_iff (F.bounded hF)]
  unfold FlipNCP.P
  constructor
  · rintro ⟨σ, vs, h, hl⟩; exact ⟨σ, vs, hl, (improving_iff_isRun F hF hcut σ vs).2 h⟩
  · rintro ⟨σ, vs, hl, h⟩; exact ⟨σ, vs, (improving_iff_isRun F hF hcut σ vs).1 h, hl⟩

end FlipNCP.Hardness

/-! ### Relabelling to `Fin n` -/

namespace FlipNCP.Hardness

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- Transport a field instance along `e : V ≃ Fin n`. -/
def Field.relabel (e : V ≃ Fin n) (F : Field V) : Field (Fin n) :=
  ⟨fun i j => F.J (e.symm i) (e.symm j), fun i => F.h (e.symm i)⟩

variable (e : V ≃ Fin n) (F : Field V)

lemma relabel_wf (hF : F.Wf) : (F.relabel e).Wf :=
  ⟨fun i j => hF.1 _ _, fun i => hF.2 _⟩

lemma relabel_cut (hcut : ∀ v, F.h v = 0) : ∀ i, (F.relabel e).h i = 0 := fun i => hcut _

lemma relabel_sys (τ : Spin (Fin n)) (i : Fin n) :
    (F.relabel e).sys τ i ↔ F.sys (τ ∘ e) (e.symm i) := by
  unfold Field.sys Field.phi Field.relabel
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  rw [← Equiv.sum_comp e.symm (fun u => F.J u (e.symm i) * sgn (τ (e u)))]
  simp only [Equiv.apply_symm_apply]

lemma comp_flip (τ : Spin (Fin n)) (i : Fin n) : flip τ i ∘ e = flip (τ ∘ e) (e.symm i) := by
  funext u; simp only [Function.comp_apply, flip_apply]
  by_cases h : u = e.symm i
  · subst h; simp
  · have : e u ≠ i := fun h' => h (by rw [← h', Equiv.symm_apply_apply])
    simp [h, this]

lemma isRun_relabel : ∀ (vs : List (Fin n)) (τ : Spin (Fin n)),
    IsRun (F.relabel e).sys τ vs ↔ IsRun F.sys (τ ∘ e) (vs.map e.symm)
  | [], _ => by simp
  | i :: vs, τ => by
    rw [List.map_cons, isRun_cons, isRun_cons, relabel_sys, isRun_relabel vs, comp_flip]

lemma lam_relabel (hF : F.Wf) : lam (F.relabel e).sys = lam F.sys := by
  apply le_antisymm
  · refine lam_le _ fun τ vs h => ?_
    have := length_le_lam (F.bounded hF) ((isRun_relabel e F vs τ).1 h)
    simpa using this
  · refine lam_le _ fun σ vs h => ?_
    have h' : IsRun (F.relabel e).sys (σ ∘ e.symm) (vs.map e) := by
      rw [isRun_relabel]
      have h1 : σ ∘ e.symm ∘ e = σ := by funext u; simp
      have h2 : (vs.map e).map e.symm = vs := by simp
      simpa only [Function.comp_assoc, h1, h2] using h
    have := length_le_lam ((F.relabel e).bounded (relabel_wf e F hF)) h'
    simpa using this

/-- **Bridge**, for a cut field instance on any finite type, relabelled to `Fin n`. -/
theorem bridge_equiv (hF : F.Wf) (hcut : ∀ v, F.h v = 0) (T : ℕ) :
    T ≤ lam F.sys ↔
      FlipNCP.P (cutGraph (F.relabel e)) (cutWeights (F.relabel e)) T := by
  rw [← lam_relabel e F hF]
  exact bridge _ (relabel_wf e F hF) (relabel_cut e F hcut) T

end FlipNCP.Hardness

/-! ### Theorems C and D for `FlipNCP.P` -/

namespace FlipNCP.Hardness

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- The final instance `finalCut S Ω`, relabelled to `Fin n`. -/
def finalP (S : Field B) (Ω : ℤ) : Field (Fin (Fintype.card (Amp.AV B 10 ⊕ Bool))) :=
  (finalCut S Ω).relabel (Fintype.equivFin _)

lemma bridge_final (S : Field B) (hS : S.Wf) (Ω : ℤ) (T : ℕ) :
    T ≤ lam (finalCut S Ω).sys ↔
      FlipNCP.P (cutGraph (finalP S Ω)) (cutWeights (finalP S Ω)) T :=
  bridge_equiv _ _ (Field.toCut_wf (Amp.ampField_wf S 10 hS) Ω) (Field.toCut_isCut _ Ω) T

section
variable {VB V : Type*} [Fintype VB] [DecidableEq VB] [Fintype V] [DecidableEq V]

/-- **Theorem C for `P`.** With `S = lockB B (counter (b+40)) v` and the final instance
`G = finalP S Ω` (a graph on `Fin n` with weights in `[-1,1]`, `abs_cutWeights_le`):
`P(G, w, 2^{b+50})` on yes-instances and `¬P(G, w, 2^{b+48})` on no-instances. -/
theorem theoremC_P (B : Field VB) (hB : B.Wf) (v : VB) {Ω : ℤ}
    (hΩ : ∑ x, |(Amp.ampField (Lock.lockB B (counter (Fintype.card VB + 40)) v) 10).h x| < Ω) :
    ((∃ ws, IsRun B.sys t0 ws ∧ v ∈ ws) →
        FlipNCP.P (cutGraph (finalP (Lock.lockB B (counter (Fintype.card VB + 40)) v) Ω))
          (cutWeights (finalP (Lock.lockB B (counter (Fintype.card VB + 40)) v) Ω))
          (2 ^ (Fintype.card VB + 50))) ∧
      ((∀ ws, IsRun B.sys t0 ws → v ∉ ws) →
        ¬ FlipNCP.P (cutGraph (finalP (Lock.lockB B (counter (Fintype.card VB + 40)) v) Ω))
          (cutWeights (finalP (Lock.lockB B (counter (Fintype.card VB + 40)) v) Ω))
          (2 ^ (Fintype.card VB + 48))) := by
  have hS := Lock.lock_wf _ _ (fun u => if u = v then 1 else 0) 0 (Lock.scale3_wf B hB)
    (counter_wf (Fintype.card VB + 40))
  obtain ⟨hy, hn⟩ := theoremC_gap B hB v hΩ
  exact ⟨fun h => (bridge_final _ hS Ω _).1 (hy h),
    fun h hP => absurd ((bridge_final _ hS Ω _).2 hP) (not_le.mpr (hn h))⟩

/-- **Theorem D for `P`** (`k ≤ n₀`). -/
theorem theoremD_P (G₀ : SimpleGraph V) [DecidableRel G₀.Adj] (k : ℕ)
    (hk : k ≤ Fintype.card V) {Ω : ℤ}
    (hΩ : ∑ x, |(Amp.ampField (Lock.lockD G₀ (counter (Fintype.card V + 40)) k) 10).h x| < Ω) :
    ((∃ I, Lock.IsIndep G₀ I ∧ k ≤ I.card) →
        FlipNCP.P (cutGraph (finalP (Lock.lockD G₀ (counter (Fintype.card V + 40)) k) Ω))
          (cutWeights (finalP (Lock.lockD G₀ (counter (Fintype.card V + 40)) k) Ω))
          (2 ^ (Fintype.card V + 50))) ∧
      ((∀ I, Lock.IsIndep G₀ I → I.card < k) →
        ¬ FlipNCP.P (cutGraph (finalP (Lock.lockD G₀ (counter (Fintype.card V + 40)) k) Ω))
          (cutWeights (finalP (Lock.lockD G₀ (counter (Fintype.card V + 40)) k) Ω))
          (2 ^ (Fintype.card V + 48))) := by
  have hS := Lock.lock_wf _ _ (fun _ => 1) ((Fintype.card V : ℤ) - 2 * k + 1)
    (Lock.isField_wf G₀) (counter_wf (Fintype.card V + 40))
  obtain ⟨hy, hn⟩ := theoremD_gap G₀ k hk hΩ
  exact ⟨fun h => (bridge_final _ hS Ω _).1 (hy h),
    fun h hP => absurd ((bridge_final _ hS Ω _).2 hP) (not_le.mpr (hn h))⟩

end

end FlipNCP.Hardness
