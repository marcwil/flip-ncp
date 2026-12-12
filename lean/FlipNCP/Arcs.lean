import FlipNCP.Certificate

/-!
# Arcs and arc vectors (paper: `lem:arc`, `lem:slow-arcs`, `lem:count`)

An *arc* of a move sequence `vs` is a pair of (0-based) positions `i < j` holding the same
vertex `v` with no occurrence of `v` strictly between them (Chen et al., §2).

The *arc vector* `arcVec G σ₀ vs (i,j) : G.edgeSet → ℤ` is defined here as the coefficient
vector of the linear form `w ↦ Δ_i + Δ_j`, i.e. the sum of the changes of the cut indicators
at the two moves. With this definition `gain_add_gain` (`Δ_i + Δ_j = ⟨a, w⟩`) is immediate;
the content of the paper's `lem:arc` is then

* `arcVec_congr`: an arc vector depends only on the starting signs of *active* vertices
  (those occurring in `vs`). The proof is the cancellation argument of the paper: an edge with
  an inactive endpoint contributes `0` (`arcCoeff_eq_zero_of_not_mem`).
* `arcCoeff_mem`: every entry lies in `{-2, 0, 2}`.
* `card_arcs_le`: a sequence of length `ℓ` has at most `ℓ` arcs (used in the union bound).

Since a linear form has a unique coefficient vector, `arcVec` agrees with Chen et al.'s
explicitly defined improvement vector `impvm_{γ,H}(α)`; that explicit formula is not
formalized here.
-/

open Classical

noncomputable section

namespace FlipNCP

variable {n : ℕ}

/-- `(i, j)` is an arc of `vs` (0-based positions). -/
def IsArc (vs : List (Fin n)) (i j : ℕ) : Prop :=
  i < j ∧ j < vs.length ∧ vs[i]? = vs[j]? ∧ ∀ k ∈ Finset.Ioo i j, vs[k]? ≠ vs[i]?

/-- The finite set of arcs of `vs`. -/
def arcs (vs : List (Fin n)) : Finset (ℕ × ℕ) :=
  ((Finset.range vs.length) ×ˢ (Finset.range vs.length)).filter (fun p => IsArc vs p.1 p.2)

lemma mem_arcs {vs : List (Fin n)} {α : ℕ × ℕ} : α ∈ arcs vs ↔ IsArc vs α.1 α.2 := by
  constructor
  · intro h; exact (Finset.mem_filter.mp h).2
  · intro h
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, h⟩
    · exact Finset.mem_range.mpr (h.1.trans h.2.1)
    · exact Finset.mem_range.mpr h.2.1

/-- A sequence of length `ℓ` has at most `ℓ` arcs: an arc is determined by its left end. -/
lemma card_arcs_le (vs : List (Fin n)) : (arcs vs).card ≤ vs.length := by
  have : (arcs vs).card ≤ (Finset.range vs.length).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro α hα
      have h := mem_arcs.mp hα
      exact Finset.mem_range.mpr (h.1.trans h.2.1)
    · intro α hα β hβ hαβ
      have ha := mem_arcs.mp hα
      have hb := mem_arcs.mp hβ
      obtain ⟨i, j⟩ := α
      obtain ⟨i', j'⟩ := β
      simp only at hαβ ha hb
      subst hαβ
      rcases lt_trichotomy j j' with h | h | h
      · exact absurd ha.2.2.1.symm (hb.2.2.2 j (Finset.mem_Ioo.mpr ⟨ha.1, h⟩))
      · rw [h]
      · exact absurd hb.2.2.1.symm (ha.2.2.2 j' (Finset.mem_Ioo.mpr ⟨hb.1, h⟩))
  simpa using this

/-- Entry of the arc vector of `α` at the pair `e`. -/
def arcCoeff (σ₀ : Cut n) (vs : List (Fin n)) (α : ℕ × ℕ) (e : Sym2 (Fin n)) : ℤ :=
  (cutInd (cutAt σ₀ vs (α.1 + 1)) e - cutInd (cutAt σ₀ vs α.1) e) +
  (cutInd (cutAt σ₀ vs (α.2 + 1)) e - cutInd (cutAt σ₀ vs α.2) e)

variable (G : SimpleGraph (Fin n))

/-- The arc vector `a ∈ ℤ^E` of `α` (with respect to the starting cut `σ₀`). -/
def arcVec (σ₀ : Cut n) (vs : List (Fin n)) (α : ℕ × ℕ) : G.edgeSet → ℤ :=
  fun e => arcCoeff σ₀ vs α e.1

/-- **Arc gains are linear forms**: `Δ_i + Δ_j = ⟨a, w⟩`. -/
theorem gain_add_gain (w : G.edgeSet → ℝ) (σ₀ : Cut n) (vs : List (Fin n)) (α : ℕ × ℕ) :
    gain G w σ₀ vs α.1 + gain G w σ₀ vs α.2 =
      ∑ e : G.edgeSet, (arcVec G σ₀ vs α e : ℝ) * w e := by
  rw [gain_eq, gain_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [arcVec, arcCoeff]
  push_cast; ring

/-! ### Dependence on active signs only -/

lemma foldl_flipAt_congr (L : List (Fin n)) {σ σ' : Cut n} {z : Fin n} (h : σ z = σ' z) :
    L.foldl flipAt σ z = L.foldl flipAt σ' z := by
  induction L generalizing σ σ' with
  | nil => exact h
  | cons v L ih =>
    apply ih
    by_cases hz : z = v
    · subst hz; simp [h]
    · rw [flipAt_of_ne _ hz, flipAt_of_ne _ hz, h]

lemma foldl_flipAt_not_mem {L : List (Fin n)} {z : Fin n} (hz : z ∉ L) (σ : Cut n) :
    L.foldl flipAt σ z = σ z := by
  induction L generalizing σ with
  | nil => rfl
  | cons v L ih =>
    simp only [List.mem_cons, not_or] at hz
    simp only [List.foldl_cons]
    rw [ih hz.2, flipAt_of_ne _ hz.1]

lemma cutAt_congr {σ₀ σ₀' : Cut n} (vs : List (Fin n)) (k : ℕ) {z : Fin n}
    (h : σ₀ z = σ₀' z) : cutAt σ₀ vs k z = cutAt σ₀' vs k z :=
  foldl_flipAt_congr _ h

lemma cutAt_not_mem (σ₀ : Cut n) {vs : List (Fin n)} (k : ℕ) {z : Fin n} (hz : z ∉ vs) :
    cutAt σ₀ vs k z = σ₀ z :=
  foldl_flipAt_not_mem (fun h => hz (List.mem_of_mem_take h)) σ₀

section arc

variable {vs : List (Fin n)} {i j : ℕ}

lemma IsArc.lt_length (h : IsArc vs i j) : i < vs.length := h.1.trans h.2.1

lemma IsArc.getElem_eq (h : IsArc vs i j) : vs[j]'h.2.1 = vs[i]'h.lt_length := by
  have := h.2.2.1
  rw [List.getElem?_eq_getElem h.lt_length, List.getElem?_eq_getElem h.2.1] at this
  exact (Option.some_inj.mp this).symm

/-- The arc's vertex does not move strictly inside the arc. -/
lemma IsArc.cutAt_interior (h : IsArc vs i j) (σ₀ : Cut n) {t : ℕ} (h1 : i + 1 ≤ t)
    (h2 : t ≤ j) : cutAt σ₀ vs t (vs[i]'h.lt_length) = cutAt σ₀ vs (i + 1) (vs[i]'h.lt_length) := by
  induction t, h1 using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    have htj : t < j := by omega
    have htl : t < vs.length := htj.trans h.2.1
    rw [cutAt_succ _ _ htl]
    have hne : vs[i]'h.lt_length ≠ vs[t] := by
      intro heq
      apply h.2.2.2 t (Finset.mem_Ioo.mpr ⟨by omega, htj⟩)
      rw [List.getElem?_eq_getElem htl, List.getElem?_eq_getElem h.lt_length, heq]
    rw [flipAt_of_ne _ hne, ih (by omega)]

/-- An edge with an endpoint that never moves contributes nothing to an arc vector. -/
lemma arcCoeff_eq_zero_of_not_mem (h : IsArc vs i j) (σ₀ : Cut n) {x : Fin n} (hx : x ∉ vs)
    (y : Fin n) : arcCoeff σ₀ vs (i, j) s(x, y) = 0 := by
  set v := vs[i]'h.lt_length with hv
  have hvmem : v ∈ vs := List.getElem_mem _
  have hxv : x ≠ v := fun e => hx (e ▸ hvmem)
  have hi1 : cutAt σ₀ vs (i + 1) = flipAt (cutAt σ₀ vs i) v := cutAt_succ _ _ h.lt_length
  have hj1 : cutAt σ₀ vs (j + 1) = flipAt (cutAt σ₀ vs j) v := by
    rw [cutAt_succ _ _ h.2.1, h.getElem_eq]
  have hjv : cutAt σ₀ vs j v = !(cutAt σ₀ vs i v) := by
    rw [h.cutAt_interior σ₀ h.1 le_rfl, hi1, flipAt_self]
  simp only [arcCoeff, cutInd_mk, hi1, hj1, flipAt_of_ne _ hxv, cutAt_not_mem _ _ hx]
  by_cases hy : y = v
  · rw [hy, flipAt_self, flipAt_self, hjv]
    cases σ₀ x <;> cases cutAt σ₀ vs i v <;> simp
  · rw [flipAt_of_ne _ hy, flipAt_of_ne _ hy]
    simp

/-- **Arc vectors depend only on the initial signs of active vertices.** -/
theorem arcCoeff_congr (h : IsArc vs i j) {σ₀ σ₀' : Cut n} (hσ : ∀ z ∈ vs, σ₀ z = σ₀' z)
    (e : Sym2 (Fin n)) : arcCoeff σ₀ vs (i, j) e = arcCoeff σ₀' vs (i, j) e := by
  induction e using Sym2.ind with
  | _ x y =>
    by_cases hx : x ∈ vs
    · by_cases hy : y ∈ vs
      · have hx' : ∀ k, cutAt σ₀ vs k x = cutAt σ₀' vs k x :=
          fun k => cutAt_congr vs k (hσ x hx)
        have hy' : ∀ k, cutAt σ₀ vs k y = cutAt σ₀' vs k y :=
          fun k => cutAt_congr vs k (hσ y hy)
        simp only [arcCoeff, cutInd_mk, hx', hy']
      · rw [Sym2.eq_swap, arcCoeff_eq_zero_of_not_mem h _ hy,
          arcCoeff_eq_zero_of_not_mem h _ hy]
    · rw [arcCoeff_eq_zero_of_not_mem h _ hx, arcCoeff_eq_zero_of_not_mem h _ hx]

theorem arcVec_congr (h : IsArc vs i j) {σ₀ σ₀' : Cut n} (hσ : ∀ z ∈ vs, σ₀ z = σ₀' z) :
    arcVec G σ₀ vs (i, j) = arcVec G σ₀' vs (i, j) :=
  funext fun e => arcCoeff_congr h hσ e.1

/-- Change of a cut indicator under one flip: `0` if `v ∉ e`, else `±1` (for `e` non-diagonal). -/
lemma cutInd_flipAt_sub (σ : Cut n) (v x y : Fin n) :
    cutInd (flipAt σ v) s(x, y) - cutInd σ s(x, y) =
      if (x = v ∨ y = v) ∧ x ≠ y then (if σ x ≠ σ y then -1 else 1) else 0 := by
  by_cases hxy : x = y
  · subst hxy; simp
  by_cases hx : x = v
  · subst hx
    have hy : y ≠ x := Ne.symm hxy
    simp only [cutInd_mk, flipAt_self, flipAt_of_ne _ hy]
    cases σ x <;> cases σ y <;> simp [hxy]
  by_cases hy : y = v
  · subst hy
    simp only [cutInd_mk, flipAt_self, flipAt_of_ne _ hx]
    cases σ x <;> cases σ y <;> simp [hxy]
  · simp [flipAt_of_ne _ hx, flipAt_of_ne _ hy, hx, hy]

/-- **Entries of arc vectors lie in `{-2, 0, 2}`.** -/
theorem arcCoeff_mem (h : IsArc vs i j) (σ₀ : Cut n) (e : Sym2 (Fin n)) :
    arcCoeff σ₀ vs (i, j) e ∈ ({-2, 0, 2} : Set ℤ) := by
  induction e using Sym2.ind with
  | _ x y =>
    have hi1 : cutAt σ₀ vs (i + 1) = flipAt (cutAt σ₀ vs i) (vs[i]'h.lt_length) :=
      cutAt_succ _ _ h.lt_length
    have hj1 : cutAt σ₀ vs (j + 1) = flipAt (cutAt σ₀ vs j) (vs[i]'h.lt_length) := by
      rw [cutAt_succ _ _ h.2.1, h.getElem_eq]
    simp only [arcCoeff, hi1, hj1, cutInd_flipAt_sub]
    split_ifs <;> simp

end arc

/-- A move sequence is *nontrivial* (w.r.t. `σ₀`) if all of its arc vectors are nonzero.
Chen et al. define nontriviality as "every arc has nonempty interior", which is equivalent
(their entries are nonzero exactly at interior neighbours) and independent of `σ₀`. -/
def Nontrivial (σ₀ : Cut n) (vs : List (Fin n)) : Prop :=
  ∀ α ∈ arcs vs, arcVec G σ₀ vs α ≠ 0

end FlipNCP
