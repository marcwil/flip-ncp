import Mathlib

/-!
# Hardness infrastructure: flip systems, improving runs, longest runs

The hardness results of the paper (`sec:P`, `sec:Q`, `app:amplifier`) build
explicit weighted graphs out of pieces (disjoint unions, a ground vertex, gadgets glued onto a
base instance). The model of `FlipNCP/Basic.lean` (a `SimpleGraph (Fin n)` with weights on
its edge subtype) is awkward for such constructions, so this file sets up a model on an
arbitrary finite vertex type. A Max-Cut instance here (`Field.ofCut w`, integer weights) has
the same improving flips as in `Basic.lean`: `FlipNCP/Hardness/Bridge.lean` proves that
flipping `v` changes the cut weight by `-σ_vφ_v/W` and that `T ≤ lam F.sys ↔ FlipNCP.P …`.

* A *spin configuration* is `σ : V → Bool` (`true` = `+1`, `false` = `-1`).
* A *flip system* `R : FlipSys V` says which single-vertex flips are allowed in which state.
  Improving flips of a weighted instance are one example; the rule systems of the amplifier
  proof (paper: `cl:switch-rules`, `cl:base-rule`) are another.
* `IsRun R σ vs`: the list `vs` of vertices can be flipped one after another from `σ`, each
  flip being allowed at the moment it is made.
* `lam R` (the paper's `Λ`) is the supremum of run lengths over all starts, and
  `lamFrom R t` (the paper's `L_t`) the supremum of run lengths from `t`.
* `Field V`: the *field model* `E(σ) = ∑_{u<v} J_{uv} σ_u σ_v + ∑_v h_v σ_v` of the paper
  (`sec:P:plan`), with integer weights. A flip of `v` is improving iff `σ_v φ_v < 0`, where
  `φ_v = h_v + ∑_u J_{uv} σ_u`. A Max-Cut instance with weights `w` is the field instance with
  `J = -w`, `h = 0` (`Field.ofCut`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace FlipNCP.Hardness

variable {V W : Type*}

/-- The spin `±1` of a side. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

@[simp] lemma sgn_true : sgn true = 1 := rfl
@[simp] lemma sgn_false : sgn false = -1 := rfl
@[simp] lemma sgn_not (b : Bool) : sgn (!b) = - sgn b := by cases b <;> rfl
@[simp] lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> rfl
lemma sgn_eq_or (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp
lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> rfl
lemma sgn_mul_sgn (a b : Bool) : sgn a * sgn b = sgn (a == b) := by
  cases a <;> cases b <;> rfl
lemma sgn_inj {a b : Bool} : sgn a = sgn b ↔ a = b := by cases a <;> cases b <;> decide

/-- Spin configurations. -/
abbrev Spin (V : Type*) := V → Bool

section Flip
variable [DecidableEq V]

/-- Flip vertex `v`. -/
def flip (σ : Spin V) (v : V) : Spin V := Function.update σ v (!σ v)

@[simp] lemma flip_self (σ : Spin V) (v : V) : flip σ v v = !σ v := by simp [flip]

lemma flip_of_ne (σ : Spin V) {v z : V} (h : z ≠ v) : flip σ v z = σ z := by
  simp [flip, Function.update_of_ne h]

lemma flip_apply (σ : Spin V) (v z : V) : flip σ v z = if z = v then !σ z else σ z := by
  by_cases h : z = v
  · subst h; simp
  · simp [flip_of_ne σ h, h]

@[simp] lemma flip_flip (σ : Spin V) (v : V) : flip (flip σ v) v = σ := by
  funext z; by_cases h : z = v
  · subst h; simp
  · simp [flip_of_ne _ h]

/-- The configuration reached after flipping the vertices of `vs` in order. -/
def final (σ : Spin V) (vs : List V) : Spin V := vs.foldl flip σ

@[simp] lemma final_nil (σ : Spin V) : final σ [] = σ := rfl
@[simp] lemma final_cons (σ : Spin V) (v : V) (vs : List V) :
    final σ (v :: vs) = final (flip σ v) vs := rfl
lemma final_append (σ : Spin V) (a b : List V) : final σ (a ++ b) = final (final σ a) b := by
  simp [final, List.foldl_append]

/-- Flipping does not change vertices that are not flipped. -/
lemma final_of_not_mem (σ : Spin V) (vs : List V) {z : V} (hz : z ∉ vs) : final σ vs z = σ z := by
  induction vs generalizing σ with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.mem_cons, not_or] at hz
    rw [final_cons, ih _ hz.2, flip_of_ne _ hz.1]

/-- Flipping a duplicate-free list flips exactly its members. -/
lemma final_of_nodup (σ : Spin V) (vs : List V) (hnd : vs.Nodup) (z : V) :
    final σ vs z = if z ∈ vs then !σ z else σ z := by
  induction vs generalizing σ with
  | nil => simp
  | cons v vs ih =>
    rw [List.nodup_cons] at hnd
    rw [final_cons, ih _ hnd.2]
    by_cases hzv : z = v
    · subst hzv; simp [hnd.1]
    · simp [flip_of_ne _ hzv, hzv]

end Flip

/-- A flip system: `R σ v` means that flipping `v` is allowed in state `σ`. -/
abbrev FlipSys (V : Type*) := Spin V → V → Prop

section Runs
variable [DecidableEq V]

/-- `vs` is a run of `R` from `σ`: each flip is allowed in the state in which it is made. -/
def IsRun (R : FlipSys V) : Spin V → List V → Prop
  | _, [] => True
  | σ, v :: vs => R σ v ∧ IsRun R (flip σ v) vs

variable {R : FlipSys V}

@[simp] lemma isRun_nil (σ : Spin V) : IsRun R σ [] := trivial
@[simp] lemma isRun_cons (σ : Spin V) (v : V) (vs : List V) :
    IsRun R σ (v :: vs) ↔ R σ v ∧ IsRun R (flip σ v) vs := Iff.rfl

lemma isRun_append (σ : Spin V) (a b : List V) :
    IsRun R σ (a ++ b) ↔ IsRun R σ a ∧ IsRun R (final σ a) b := by
  induction a generalizing σ with
  | nil => simp
  | cons v a ih => simp [ih, and_assoc]

lemma isRun_singleton (σ : Spin V) (v : V) : IsRun R σ [v] ↔ R σ v := by simp

/-- Runs are monotone in the flip system. -/
lemma IsRun.mono {R' : FlipSys V} (hR : ∀ σ v, R σ v → R' σ v) :
    ∀ {σ : Spin V} {vs : List V}, IsRun R σ vs → IsRun R' σ vs
  | _, [], _ => trivial
  | _, _ :: _, h => ⟨hR _ _ h.1, IsRun.mono hR h.2⟩

/-- Runs of systems that agree are the same. -/
lemma isRun_congr {R' : FlipSys V} (hR : ∀ σ v, R σ v ↔ R' σ v) (σ : Spin V) (vs : List V) :
    IsRun R σ vs ↔ IsRun R' σ vs :=
  ⟨IsRun.mono fun σ v => (hR σ v).1, IsRun.mono fun σ v => (hR σ v).2⟩

/-- Pairwise non-interacting allowed flips can be made in any order: if every `v ∈ vs` is
allowed in `σ` and stays allowed after flipping other members of `vs`, then `vs` is a run. -/
lemma isRun_of_independent (vs : List V) (hnd : vs.Nodup) (σ : Spin V)
    (hall : ∀ v ∈ vs, ∀ τ : Spin V, (∀ z, z ∉ vs → τ z = σ z) → τ v = σ v → R τ v) :
    IsRun R σ vs := by
  induction vs generalizing σ with
  | nil => trivial
  | cons v vs ih =>
    rw [List.nodup_cons] at hnd
    refine ⟨hall v (by simp) σ (fun _ _ => rfl) rfl, ih hnd.2 _ ?_⟩
    intro u hu τ hτ hτu
    have huv : u ≠ v := fun h => hnd.1 (h ▸ hu)
    apply hall u (by simp [hu]) τ
    · intro z hz
      simp only [List.mem_cons, not_or] at hz
      rw [hτ z hz.2, flip_of_ne _ hz.1]
    · rw [hτu, flip_of_ne _ huv]

/-! ### Counting flips with a potential -/

/-- `vs.length = ∑_x (number of occurrences of x)`. -/
lemma length_eq_sum_count [Fintype V] [BEq V] [LawfulBEq V] (vs : List V) : vs.length = ∑ x, vs.count x := by
  induction vs with
  | nil => simp
  | cons a vs ih =>
    simp only [List.length_cons, List.count_cons, ih, Finset.sum_add_distrib]
    simp

/-- **Potential counting.** If no allowed flip increases `Φ` and every allowed flip of a vertex
in `A` decreases it, then a run makes at most `Φ(σ₀) - Φ(end)` flips of vertices in `A`. -/
lemma filter_length_add_le_of_potential (A : V → Bool) (Φ : Spin V → ℕ)
    (hmono : ∀ σ v, R σ v → Φ (flip σ v) ≤ Φ σ)
    (hdec : ∀ σ v, R σ v → A v → Φ (flip σ v) < Φ σ) :
    ∀ (σ : Spin V) (vs : List V), IsRun R σ vs →
      (vs.filter A).length + Φ (final σ vs) ≤ Φ σ
  | σ, [], _ => by simp
  | σ, v :: vs, h => by
    have ih := filter_length_add_le_of_potential A Φ hmono hdec (flip σ v) vs h.2
    rw [final_cons]
    by_cases hA : A v
    · rw [List.filter_cons_of_pos hA, List.length_cons]
      have := hdec σ v h.1 hA; omega
    · rw [List.filter_cons_of_neg hA]
      have := hmono σ v h.1; omega

lemma filter_length_le_of_potential (A : V → Bool) (Φ : Spin V → ℕ)
    (hmono : ∀ σ v, R σ v → Φ (flip σ v) ≤ Φ σ)
    (hdec : ∀ σ v, R σ v → A v → Φ (flip σ v) < Φ σ) {σ : Spin V} {vs : List V}
    (h : IsRun R σ vs) : (vs.filter A).length ≤ Φ σ :=
  le_trans (Nat.le_add_right _ _) (filter_length_add_le_of_potential A Φ hmono hdec σ vs h)

lemma count_le_of_potential [BEq V] [LawfulBEq V] (a : V) (Φ : Spin V → ℕ)
    (hmono : ∀ σ v, R σ v → Φ (flip σ v) ≤ Φ σ)
    (hdec : ∀ σ, R σ a → Φ (flip σ a) < Φ σ) {σ : Spin V} {vs : List V}
    (h : IsRun R σ vs) : vs.count a ≤ Φ σ := by
  rw [List.count_eq_length_filter]
  refine filter_length_le_of_potential (fun x => x == a) Φ hmono ?_ h
  intro σ v hv hva
  simp only [beq_iff_eq] at hva
  subst hva; exact hdec σ hv

/-- A state-dependent count along a run: `countW f σ vs = ∑_t f(σ_t, v_t)`. -/
def countW (f : Spin V → V → ℕ) : Spin V → List V → ℕ
  | _, [] => 0
  | σ, v :: vs => f σ v + countW f (flip σ v) vs

@[simp] lemma countW_nil (f : Spin V → V → ℕ) (σ : Spin V) : countW f σ [] = 0 := rfl
@[simp] lemma countW_cons (f : Spin V → V → ℕ) (σ : Spin V) (v : V) (vs : List V) :
    countW f σ (v :: vs) = f σ v + countW f (flip σ v) vs := rfl

lemma countW_append (f : Spin V → V → ℕ) (σ : Spin V) (a b : List V) :
    countW f σ (a ++ b) = countW f σ a + countW f (final σ a) b := by
  induction a generalizing σ with
  | nil => simp
  | cons v a ih => simp [ih, add_assoc]

/-- A state-independent count is `c ·` a filter length. -/
lemma countW_const (p : V → Bool) (c : ℕ) (σ : Spin V) (vs : List V) :
    countW (fun _ v => if p v then c else 0) σ vs = c * (vs.filter p).length := by
  induction vs generalizing σ with
  | nil => simp
  | cons v vs ih =>
    rw [countW_cons, ih]
    by_cases h : p v
    · simp [h, List.filter_cons_of_pos, mul_add, add_comm]
    · simp [h, List.filter_cons_of_neg]

/-- **Weighted potential counting.** If every allowed move satisfies
`Φ(σ') + f(σ, v) ≤ Φ(σ) + g(σ, v)`, then along a run `∑ f ≤ Φ(σ₀) + ∑ g`. -/
lemma countW_le_of_potential (f g : Spin V → V → ℕ) (Φ : Spin V → ℕ)
    (h : ∀ σ v, R σ v → Φ (flip σ v) + f σ v ≤ Φ σ + g σ v) :
    ∀ {σ : Spin V} {vs : List V}, IsRun R σ vs → countW f σ vs ≤ Φ σ + countW g σ vs
  | _, [], _ => by simp
  | σ, v :: vs, hr => by
    have := countW_le_of_potential f g Φ h hr.2
    have h1 := h σ v hr.1
    simp only [countW_cons]; omega

/-- Filter lengths of disjoint predicates add. -/
lemma length_filter_or (p q : V → Bool) (hpq : ∀ v, ¬ (p v ∧ q v)) (vs : List V) :
    (vs.filter fun v => p v || q v).length = (vs.filter p).length + (vs.filter q).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have := hpq v
    by_cases hp : p v <;> by_cases hq : q v <;> simp_all [List.filter_cons] <;> omega

/-! ### Longest runs -/

/-- Lengths of runs from any start. -/
def runLengths (R : FlipSys V) : Set ℕ := {k | ∃ σ vs, IsRun R σ vs ∧ vs.length = k}

/-- Lengths of runs from `t`. -/
def runLengthsFrom (R : FlipSys V) (t : Spin V) : Set ℕ := {k | ∃ vs, IsRun R t vs ∧ vs.length = k}

/-- `Λ_any`: the length of a longest run from any start (`0` if runs are unbounded; all
results below assume or prove boundedness). -/
noncomputable def lam (R : FlipSys V) : ℕ := sSup (runLengths R)

/-- `L_t`: the length of a longest run from `t`. -/
noncomputable def lamFrom (R : FlipSys V) (t : Spin V) : ℕ := sSup (runLengthsFrom R t)

/-- Runs have bounded length. -/
def Bounded (R : FlipSys V) : Prop := ∃ B, ∀ σ vs, IsRun R σ vs → vs.length ≤ B

lemma zero_mem_runLengths : 0 ∈ runLengths R :=
  show ∃ σ vs, IsRun R σ vs ∧ vs.length = 0 from ⟨fun _ => false, [], trivial, rfl⟩

lemma zero_mem_runLengthsFrom (t : Spin V) : 0 ∈ runLengthsFrom R t :=
  show ∃ vs, IsRun R t vs ∧ vs.length = 0 from ⟨[], trivial, rfl⟩

lemma bddAbove_runLengths (hR : Bounded R) : BddAbove (runLengths R) := by
  obtain ⟨B, hB⟩ := hR
  exact ⟨B, by rintro k ⟨σ, vs, h, rfl⟩; exact hB σ vs h⟩

lemma bddAbove_runLengthsFrom (hR : Bounded R) (t : Spin V) : BddAbove (runLengthsFrom R t) := by
  obtain ⟨B, hB⟩ := hR
  exact ⟨B, by rintro k ⟨vs, h, rfl⟩; exact hB t vs h⟩

/-- Every run is at most `Λ_any` long. -/
lemma length_le_lam (hR : Bounded R) {σ : Spin V} {vs : List V} (h : IsRun R σ vs) :
    vs.length ≤ lam R :=
  le_csSup (bddAbove_runLengths hR) ⟨σ, vs, h, rfl⟩

lemma length_le_lamFrom (hR : Bounded R) {t : Spin V} {vs : List V} (h : IsRun R t vs) :
    vs.length ≤ lamFrom R t :=
  le_csSup (bddAbove_runLengthsFrom hR t) ⟨vs, h, rfl⟩

/-- `Λ_any ≤ B` as soon as every run has length `≤ B`. -/
lemma lam_le (B : ℕ) (hB : ∀ σ vs, IsRun R σ vs → vs.length ≤ B) : lam R ≤ B := by
  apply csSup_le ⟨0, zero_mem_runLengths⟩
  rintro k ⟨σ, vs, h, rfl⟩; exact hB σ vs h

lemma lamFrom_le (t : Spin V) (B : ℕ) (hB : ∀ vs, IsRun R t vs → vs.length ≤ B) :
    lamFrom R t ≤ B := by
  apply csSup_le ⟨0, zero_mem_runLengthsFrom t⟩
  rintro k ⟨vs, h, rfl⟩; exact hB vs h

/-- A longest run exists. -/
lemma exists_run_length_eq_lam (hR : Bounded R) :
    ∃ σ vs, IsRun R σ vs ∧ vs.length = lam R :=
  Nat.sSup_mem ⟨0, zero_mem_runLengths⟩ (bddAbove_runLengths hR)

lemma exists_run_length_eq_lamFrom (hR : Bounded R) (t : Spin V) :
    ∃ vs, IsRun R t vs ∧ vs.length = lamFrom R t :=
  Nat.sSup_mem ⟨0, zero_mem_runLengthsFrom t⟩ (bddAbove_runLengthsFrom hR t)

lemma lamFrom_le_lam (hR : Bounded R) (t : Spin V) : lamFrom R t ≤ lam R := by
  obtain ⟨vs, h, hl⟩ := exists_run_length_eq_lamFrom hR t
  rw [← hl]; exact length_le_lam hR h

/-- Prepending an allowed move: `L_{flip τ v} + 1 ≤ L_τ`. -/
lemma lamFrom_flip_add_one_le (hR : Bounded R) {τ : Spin V} {v : V} (h : R τ v) :
    lamFrom R (flip τ v) + 1 ≤ lamFrom R τ := by
  obtain ⟨vs, hr, hl⟩ := exists_run_length_eq_lamFrom hR (flip τ v)
  have := length_le_lamFrom hR (show IsRun R τ (v :: vs) from ⟨h, hr⟩)
  simp only [List.length_cons] at this; omega

lemma le_lam_iff (hR : Bounded R) (L : ℕ) : L ≤ lam R ↔ ∃ σ vs, IsRun R σ vs ∧ L ≤ vs.length := by
  constructor
  · intro hL
    obtain ⟨σ, vs, h, hl⟩ := exists_run_length_eq_lam hR
    exact ⟨σ, vs, h, hl ▸ hL⟩
  · rintro ⟨σ, vs, h, hl⟩; exact hl.trans (length_le_lam hR h)

end Runs

/-! ### The field model -/

/-- A field instance: couplings `J` and fields `h`, with integer values. -/
structure Field (V : Type*) where
  J : V → V → ℤ
  h : V → ℤ

namespace Field

/-- The Max-Cut instance with symmetric weights `w`, as a field instance (`J = -w`, `h = 0`).
Its improving flips are exactly the flips that strictly increase the cut weight
(`improving_iff_isRun` in `FlipNCP/Hardness/Bridge.lean`, for `w = -J/W` on `Fin n`). -/
def ofCut (w : V → V → ℤ) : Field V := ⟨fun u v => - w u v, fun _ => 0⟩

/-- A field instance is a Max-Cut instance if it has no fields. -/
def IsCut (S : Field V) : Prop := ∀ v, S.h v = 0

/-- Well-formed: `J` symmetric with zero diagonal. -/
def Wf (S : Field V) : Prop := (∀ u v, S.J u v = S.J v u) ∧ ∀ v, S.J v v = 0

variable [Fintype V]

/-- The local field `φ_v(σ) = h_v + ∑_u J_{uv} σ_u`. -/
def phi (S : Field V) (σ : Spin V) (v : V) : ℤ := S.h v + ∑ u, S.J u v * sgn (σ u)

/-- Improving flips: `σ_v φ_v < 0` (flipping `v` raises the energy by `-2σ_vφ_v > 0`). -/
def sys (S : Field V) : FlipSys V := fun σ v => sgn (σ v) * S.phi σ v < 0

/-- Twice the energy: `∑_{u,v} J_{uv}σ_uσ_v + 2∑_v h_vσ_v`. -/
def energy2 (S : Field V) (σ : Spin V) : ℤ :=
  ∑ u, ∑ v, S.J u v * sgn (σ u) * sgn (σ v) + 2 * ∑ v, S.h v * sgn (σ v)

variable [DecidableEq V]

omit [Fintype V] in
lemma sgn_flip (σ : Spin V) (v u : V) :
    sgn (flip σ v u) = sgn (σ u) - if u = v then 2 * sgn (σ v) else 0 := by
  by_cases h : u = v
  · subst h; simp; ring
  · simp [flip_of_ne σ h, h]

/-- Flipping `v` changes twice the energy by `-4σ_vφ_v`. -/
lemma energy2_flip (S : Field V) (hS : S.Wf) (σ : Spin V) (v : V) :
    S.energy2 (flip σ v) = S.energy2 σ - 4 * (sgn (σ v) * S.phi σ v) := by
  unfold energy2 phi
  simp only [sgn_flip, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h1 : ∑ u, S.J u v * sgn (σ u) * (2 * sgn (σ v)) =
      ∑ u, S.J v u * (2 * sgn (σ v)) * sgn (σ u) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hS.1 u v]; ring
  have h2 : (∑ x, ∑ y, if x = v then S.J x y * (2 * sgn (σ v)) * sgn (σ y) else 0) =
      ∑ y, S.J v y * (2 * sgn (σ v)) * sgn (σ y) := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [h1, h2, hS.2 v]
  have h3 : ∀ u, S.J v u * (2 * sgn (σ v)) * sgn (σ u) = 2 * (sgn (σ v) * (S.J u v * sgn (σ u))) := by
    intro u; rw [hS.1 v u]; ring
  simp only [h3, ← Finset.mul_sum]
  ring

/-- An improving flip raises twice the energy by at least `4`. -/
lemma energy2_add_four_le (S : Field V) (hS : S.Wf) {σ : Spin V} {v : V} (h : S.sys σ v) :
    S.energy2 σ + 4 ≤ S.energy2 (flip σ v) := by
  rw [energy2_flip S hS]; unfold sys at h; omega

lemma energy2_final (S : Field V) (hS : S.Wf) :
    ∀ {σ : Spin V} {vs : List V}, IsRun S.sys σ vs →
      S.energy2 σ + 4 * vs.length ≤ S.energy2 (final σ vs)
  | _, [], _ => by simp
  | σ, v :: vs, h => by
    have h1 := energy2_add_four_le S hS h.1
    have h2 := energy2_final S hS h.2
    simp only [final_cons, List.length_cons]; push_cast; linarith

/-- The total absolute weight `∑_{u,v}|J_{uv}| + 2∑_v|h_v|`, bounding `|energy2|`. -/
def totalWeight (S : Field V) : ℤ := ∑ u, ∑ v, |S.J u v| + 2 * ∑ v, |S.h v|

omit [DecidableEq V] in
lemma abs_energy2_le (S : Field V) (σ : Spin V) : |S.energy2 σ| ≤ S.totalWeight := by
  unfold energy2 totalWeight
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    simp [abs_mul, abs_sgn]
  · rw [abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    simp [abs_mul, abs_sgn]

/-- Every run of a well-formed field instance has length at most `totalWeight / 2`. -/
lemma length_le_of_isRun (S : Field V) (hS : S.Wf) {σ : Spin V} {vs : List V}
    (h : IsRun S.sys σ vs) : (vs.length : ℤ) * 2 ≤ S.totalWeight := by
  have h1 := energy2_final S hS h
  have h2 := abs_le.mp (abs_energy2_le S σ)
  have h3 := abs_le.mp (abs_energy2_le S (final σ vs))
  linarith

/-- Improving runs of a well-formed field instance are bounded. -/
theorem bounded (S : Field V) (hS : S.Wf) : Bounded S.sys :=
  ⟨S.totalWeight.toNat, fun σ vs h => by
    have := length_le_of_isRun S hS h
    omega⟩

end Field

end FlipNCP.Hardness
