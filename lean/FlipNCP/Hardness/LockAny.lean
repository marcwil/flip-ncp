import FlipNCP.Hardness.Counter

/-!
# Theorem B.3: the lock from any start (paper: `lem:lock` (c))

For the lock `S = lock Bf D c κ` with `∑_u |c_u| - κ < 2λ_j` for every counter vertex `j`
(so `a*` prefers `+1` whenever the counter is not at `-1`, `lock_ast_pos`):
`Λ_any(S) ≤ 5·2^{|B|} + 2Λ_any(D) + |D| + 1` (`lock_lam_le`).

The proof follows the paper's phases, each as an induction on the run:
* `P3` (`a* = +`, counter energy above its value at `-1`): `a*` never flips and the counter
  never returns to `-1`; the run splits into a run of `B` (with `a*` fixed) and a run of `D`;
* `P2` (counter at `-1`): until the counter moves, `(B, a*)` is a field instance on
  `|B|+1` vertices (`lockF`); the counter can only move with `a* = +`, which enters `P3`;
* `P1a` (`a* = +`, counter not at `-1`) and `P1b` (`a* = -`, counter not at `-1`, locked).
-/

set_option linter.unusedSectionVars false

open Finset

namespace FlipNCP.Hardness.Lock

variable {VB VD : Type*} [Fintype VB] [DecidableEq VB] [Fintype VD] [DecidableEq VD]
variable (Bf : Field VB) (D : Field VD) (c : VB → ℤ) (κ : ℤ)

/-- The base with `a*` frozen at `s`. -/
def Bfs (s : Bool) : Field VB := ⟨Bf.J, fun u => Bf.h u + c u * sgn s⟩

lemma Bfs_wf (hB : Bf.Wf) (s : Bool) : (Bfs Bf c s).Wf := hB

lemma Bfs_phi (s : Bool) (τ : Spin VB) (u : VB) :
    (Bfs Bf c s).phi τ u = Bf.phi τ u + c u * sgn s := by
  simp [Field.phi, Bfs]; ring

/-- The empty counter. -/
def D0 : Field Empty := ⟨fun _ _ => 0, fun _ => 0⟩

/-- `(B, a*)` with the counter at `-1`: a field instance on `|B| + 1` vertices. -/
def lockF : Field (LV VB Empty) := lock Bf D0 c κ

/-- Forget the counter. -/
def fproj (σ : Spin (LV VB VD)) : Spin (LV VB Empty)
  | .inl u => σ (.inl u)
  | .inr none => σ ast
  | .inr (some e) => e.elim

lemma bpart_fproj (σ : Spin (LV VB VD)) : bpart (fproj σ) = bpart σ := rfl

lemma fproj_flip_bu (σ : Spin (LV VB VD)) (u : VB) :
    fproj (flip σ (bu u)) = flip (fproj σ) (bu u) := by
  funext x; rcases x with u' | _ | e
  · simp only [fproj, flip_apply]; by_cases h : u' = u <;> simp [h]
  · simp [fproj, flip_apply]
  · exact e.elim

lemma fproj_flip_ast (σ : Spin (LV VB VD)) : fproj (flip σ ast) = flip (fproj σ) ast := by
  funext x; rcases x with u' | _ | e
  · simp [fproj, flip_apply]
  · simp [fproj, flip_apply]
  · exact e.elim

lemma lock_bu_iff (σ : Spin (LV VB VD)) (u : VB) :
    (lock Bf D c κ).sys σ (bu u) ↔ (Bfs Bf c (σ ast)).sys (bpart σ) u := by
  unfold Field.sys; rw [lock_phi_bu, Bfs_phi]; rfl

lemma lock_ast_t0 {σ : Spin (LV VB VD)} (hd : dpart σ = t0) :
    (lock Bf D c κ).phi σ ast = (lockF Bf c κ).phi (fproj σ) ast := by
  unfold lockF; rw [lock_phi_ast, lock_phi_ast]
  have : ∀ j, σ (dv j) = false := fun j => congrFun hd j
  simp [this, fproj, D0]; ring

lemma lock_F_iff {σ : Spin (LV VB VD)} (hd : dpart σ = t0) (x : LV VB VD)
    (hx : ∀ j, x ≠ dv j) :
    ∃ y, (fproj (flip σ x) = flip (fproj σ) y) ∧
      ((lock Bf D c κ).sys σ x ↔ (lockF Bf c κ).sys (fproj σ) y) := by
  rcases x with u | _ | j
  · refine ⟨bu u, fproj_flip_bu σ u, ?_⟩
    rw [lock_bu_iff]; unfold lockF; rw [lock_bu_iff]; rfl
  · refine ⟨ast, fproj_flip_ast σ, ?_⟩
    unfold Field.sys; rw [lock_ast_t0 Bf D c κ hd]; rfl
  · exact absurd rfl (hx j)

variable {Bf D c κ}

lemma lock_ast_pos (hlam : ∀ j, (∑ u, |c u|) - κ < 2 * lamD D j) (σ : Spin (LV VB VD))
    {j : VD} (hj : σ (dv j) = true) : 0 < (lock Bf D c κ).phi σ ast := by
  rw [lock_phi_ast]
  have hnn : ∀ j', 0 ≤ lamD D j' + lamD D j' * sgn (σ (dv j')) := by
    intro j'
    have := Counter.lamD_nonneg D j'
    rcases sgn_eq_or (σ (dv j')) with h | h <;> rw [h] <;> linarith
  have h1 := Finset.single_le_sum (fun j' _ => hnn j') (mem_univ j)
  rw [hj, sgn_true] at h1
  have h2 : -(∑ u, |c u|) ≤ ∑ u, c u * sgn (σ (bu u)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun u _ => by
      rcases sgn_eq_or (σ (bu u)) with h | h <;> rw [h] <;>
        [have := neg_abs_le (c u); have := le_abs_self (c u)] <;> linarith
  have h3 := hlam j
  have : (∑ j, lamD D j) + (∑ j, lamD D j * sgn (σ (dv j))) =
      ∑ j, (lamD D j + lamD D j * sgn (σ (dv j))) := by rw [Finset.sum_add_distrib]
  linarith

lemma exists_true_of_ne_t0 {τ : Spin VD} (h : τ ≠ t0) : ∃ j, τ j = true := by
  by_contra hn; simp only [not_exists, Bool.not_eq_true] at hn
  exact h (funext fun j => by simpa [t0] using hn j)

/-- `a* = +` cannot flip while the counter is not at `-1`. -/
lemma ast_stuck (hlam : ∀ j, (∑ u, |c u|) - κ < 2 * lamD D j) {σ : Spin (LV VB VD)}
    (ha : σ ast = true) (hd : dpart σ ≠ t0) : ¬ (lock Bf D c κ).sys σ ast := by
  obtain ⟨j, hj⟩ := exists_true_of_ne_t0 hd
  have := lock_ast_pos (Bf := Bf) hlam σ hj
  unfold Field.sys; rw [ha, sgn_true]; linarith

/-- Number of counter vertices at `+1`. -/
def nT (τ : Spin VD) : ℕ := (univ.filter fun j => τ j = true).card

lemma nT_flip {τ : Spin VD} {j : VD} (h : τ j = true) : nT (flip τ j) + 1 = nT τ := by
  unfold nT
  rw [show (univ.filter fun j' => flip τ j j' = true) = (univ.filter fun j' => τ j' = true).erase j by
    ext j'; by_cases e : j' = j
    · subst e; simp [flip_apply]; exact h
    · simp [flip_apply, e]]
  rw [Finset.card_erase_add_one (by simpa using h)]

variable (hB : Bf.Wf) (hD : D.Wf) (hlam : ∀ j, (∑ u, |c u|) - κ < 2 * lamD D j)
include hB hD hlam

/-- Phase 3. -/
lemma P3 : ∀ (vs : List (LV VB VD)) (σ : Spin (LV VB VD)), σ ast = true →
    D.energy2 t0 < D.energy2 (dpart σ) → IsRun (lock Bf D c κ).sys σ vs →
    ∃ wB wD, IsRun (Bfs Bf c true).sys (bpart σ) wB ∧ IsRun D.sys (dpart σ) wD ∧
      vs.length = wB.length + wD.length
  | [], _, _, _, _ => ⟨[], [], trivial, trivial, rfl⟩
  | x :: vs, σ, ha, he, ⟨hx, hrest⟩ => by
    rcases x with u | _ | j
    · have h1 := (lock_bu_iff Bf D c κ σ u).1 hx; rw [ha] at h1
      obtain ⟨wB, wD, h2, h3, hl⟩ := P3 vs _ (by rw [flip_of_ne σ (by simp)]; exact ha)
        (by rw [show dpart (flip σ (bu u)) = dpart σ from funext fun j => flip_of_ne σ (by simp)]
            exact he) hrest
      refine ⟨u :: wB, wD, ⟨h1, by rw [← bpart_flip_bu]; exact h2⟩, ?_, by simp [hl]; omega⟩
      rwa [show dpart (flip σ (bu u)) = dpart σ from funext fun j => flip_of_ne σ (by simp)] at h3
    · exact absurd hx (ast_stuck hlam ha (fun h => by rw [h] at he; exact lt_irrefl _ he))
    · have h1 := (lock_dv_free Bf D c κ ha j).1 hx
      have h4 := Field.energy2_add_four_le D hD h1
      obtain ⟨wB, wD, h2, h3, hl⟩ := P3 vs _ (by rw [flip_of_ne σ (by simp)]; exact ha)
        (by rw [dpart_flip_dv]; linarith) hrest
      refine ⟨wB, j :: wD, ?_, ⟨h1, by rw [← dpart_flip_dv]; exact h3⟩, by simp [hl]; omega⟩
      rwa [show bpart (flip σ (dv j)) = bpart σ from funext fun u => flip_of_ne σ (by simp)] at h2

/-- Phase 2: the counter is at `-1`. -/
lemma P2 : ∀ (vs : List (LV VB VD)) (σ : Spin (LV VB VD)), dpart σ = t0 →
    IsRun (lock Bf D c κ).sys σ vs →
    ∃ w, IsRun (lockF Bf c κ).sys (fproj σ) w ∧
      vs.length ≤ w.length + (2 ^ Fintype.card VB + lam D.sys)
  | [], _, _, _ => ⟨[], trivial, by simp⟩
  | x :: vs, σ, hd, ⟨hx, hrest⟩ => by
    by_cases hxd : ∃ j, x = dv j
    · obtain ⟨j, rfl⟩ := hxd
      cases ha : σ ast
      · have := (lock_dv_locked Bf D c κ ha j).1 hx
        rw [show σ (dv j) = dpart σ j from rfl, hd] at this; exact absurd this (by simp [t0])
      · have h1 := (lock_dv_free Bf D c κ ha j).1 hx
        rw [hd] at h1
        have h4 := Field.energy2_add_four_le D hD h1
        obtain ⟨wB, wD, h2, h3, hl⟩ := P3 hB hD hlam vs _
          (by rw [flip_of_ne σ (by simp)]; exact ha) (by rw [dpart_flip_dv, hd]; linarith) hrest
        rw [dpart_flip_dv, hd] at h3
        have hD1 : (j :: wD).length ≤ lam D.sys :=
          length_le_lam (D.bounded hD) (show IsRun D.sys t0 (j :: wD) from ⟨h1, h3⟩)
        have hB1 := length_lt_two_pow _ (Bfs_wf Bf c hB true) h2
        refine ⟨[], trivial, ?_⟩
        simp only [List.length_cons] at hD1 ⊢; omega
    · simp only [not_exists] at hxd
      obtain ⟨y, hy, hiff⟩ := lock_F_iff Bf D c κ hd x hxd
      have hd' : dpart (flip σ x) = t0 := by
        rw [← hd]; funext j; exact flip_of_ne σ (Ne.symm (hxd j))
      obtain ⟨w, hw, hl⟩ := P2 vs _ hd' hrest
      refine ⟨y :: w, ⟨hiff.1 hx, by rw [← hy]; exact hw⟩, by simp; omega⟩

lemma P2_bound (vs : List (LV VB VD)) (σ : Spin (LV VB VD)) (hd : dpart σ = t0)
    (h : IsRun (lock Bf D c κ).sys σ vs) :
    vs.length < 2 ^ (Fintype.card VB + 1) + (2 ^ Fintype.card VB + lam D.sys) := by
  obtain ⟨w, hw, hl⟩ := P2 hB hD hlam vs σ hd h
  have := length_lt_two_pow _ (lock_wf Bf D0 c κ hB ⟨fun u => u.elim, fun u => u.elim⟩) hw
  simp only [LV, Fintype.card_sum, Fintype.card_option, Fintype.card_empty, zero_add] at this
  omega

/-- Phase 1, `a* = +`. -/
lemma P1a : ∀ (vs : List (LV VB VD)) (σ : Spin (LV VB VD)), σ ast = true → dpart σ ≠ t0 →
    IsRun (lock Bf D c κ).sys σ vs →
    ∃ wB wD, IsRun (Bfs Bf c true).sys (bpart σ) wB ∧ IsRun D.sys (dpart σ) wD ∧
      vs.length ≤ wB.length + wD.length +
        (2 ^ (Fintype.card VB + 1) + (2 ^ Fintype.card VB + lam D.sys))
  | [], _, _, _, _ => ⟨[], [], trivial, trivial, by simp⟩
  | x :: vs, σ, ha, hd, ⟨hx, hrest⟩ => by
    rcases x with u | _ | j
    · have h1 := (lock_bu_iff Bf D c κ σ u).1 hx; rw [ha] at h1
      have hdu : dpart (flip σ (bu u)) = dpart σ := funext fun j => flip_of_ne σ (by simp)
      obtain ⟨wB, wD, h2, h3, hl⟩ := P1a vs _ (by rw [flip_of_ne σ (by simp)]; exact ha)
        (by rw [hdu]; exact hd) hrest
      rw [hdu] at h3
      refine ⟨u :: wB, wD, ⟨h1, by rw [← bpart_flip_bu]; exact h2⟩, h3, by simp; omega⟩
    · exact absurd hx (ast_stuck hlam ha hd)
    · have h1 := (lock_dv_free Bf D c κ ha j).1 hx
      have hbu : bpart (flip σ (dv j)) = bpart σ := funext fun u => flip_of_ne σ (by simp)
      by_cases hd' : dpart (flip σ (dv j)) = t0
      · have := P2_bound hB hD hlam vs _ hd' hrest
        exact ⟨[], [j], trivial, ⟨h1, trivial⟩, by simp; omega⟩
      · obtain ⟨wB, wD, h2, h3, hl⟩ := P1a vs _ (by rw [flip_of_ne σ (by simp)]; exact ha)
          hd' hrest
        rw [hbu] at h2
        refine ⟨wB, j :: wD, h2, ⟨h1, by rw [← dpart_flip_dv]; exact h3⟩, by simp; omega⟩

/-- Phase 1, `a* = -` (the counter is locked). -/
lemma P1b : ∀ (vs : List (LV VB VD)) (σ : Spin (LV VB VD)), σ ast = false → dpart σ ≠ t0 →
    IsRun (lock Bf D c κ).sys σ vs →
    ∃ wB, IsRun (Bfs Bf c false).sys (bpart σ) wB ∧
      vs.length ≤ wB.length + nT (dpart σ) +
        (1 + 2 ^ Fintype.card VB + lam D.sys +
          (2 ^ (Fintype.card VB + 1) + (2 ^ Fintype.card VB + lam D.sys)))
  | [], _, _, _, _ => ⟨[], trivial, by simp⟩
  | x :: vs, σ, ha, hd, ⟨hx, hrest⟩ => by
    rcases x with u | _ | j
    · have h1 := (lock_bu_iff Bf D c κ σ u).1 hx; rw [ha] at h1
      have hdu : dpart (flip σ (bu u)) = dpart σ := funext fun j => flip_of_ne σ (by simp)
      obtain ⟨wB, h2, hl⟩ := P1b vs _ (by rw [flip_of_ne σ (by simp)]; exact ha)
        (by rw [hdu]; exact hd) hrest
      rw [hdu] at hl
      refine ⟨u :: wB, ⟨h1, by rw [← bpart_flip_bu]; exact h2⟩, by simp; omega⟩
    · have hda : dpart (flip σ ast) = dpart σ := funext fun j => flip_of_ne σ (by simp)
      obtain ⟨wB, wD, h2, h3, hl⟩ := P1a hB hD hlam vs _ (by simp [flip_apply, ha])
        (by rw [hda]; exact hd) hrest
      have hB1 := length_lt_two_pow _ (Bfs_wf Bf c hB true) h2
      have hD1 := length_le_lam (D.bounded hD) h3
      exact ⟨[], trivial, by simp; omega⟩
    · have h1 := (lock_dv_locked Bf D c κ ha j).1 hx
      have hn := nT_flip (τ := dpart σ) (j := j) h1
      rw [← dpart_flip_dv] at hn
      by_cases hd' : dpart (flip σ (dv j)) = t0
      · have := P2_bound hB hD hlam vs _ hd' hrest
        exact ⟨[], trivial, by simp; omega⟩
      · obtain ⟨wB, h2, hl⟩ := P1b vs _ (by rw [flip_of_ne σ (by simp)]; exact ha) hd' hrest
        rw [show bpart (flip σ (dv j)) = bpart σ from funext fun u => flip_of_ne σ (by simp)]
          at h2
        exact ⟨wB, h2, by simp; omega⟩

/-- **Theorem B.3** (generic lock): `Λ_any(S) ≤ 5·2^{|B|} + 2Λ_any(D) + |D| + 1`. -/
theorem lock_lam_le :
    lam (lock Bf D c κ).sys ≤
      5 * 2 ^ Fintype.card VB + 2 * lam D.sys + Fintype.card VD + 1 := by
  refine lam_le _ fun σ vs h => ?_
  have hp : 2 ^ (Fintype.card VB + 1) = 2 * 2 ^ Fintype.card VB := by rw [pow_succ]; ring
  by_cases hd : dpart σ = t0
  · have := P2_bound hB hD hlam vs σ hd h; omega
  · cases ha : σ ast
    · obtain ⟨wB, h2, hl⟩ := P1b hB hD hlam vs σ ha hd h
      have := length_lt_two_pow _ (Bfs_wf Bf c hB false) h2
      have : nT (dpart σ) ≤ Fintype.card VD := Finset.card_le_univ _
      omega
    · obtain ⟨wB, wD, h2, h3, hl⟩ := P1a hB hD hlam vs σ ha hd h
      have := length_lt_two_pow _ (Bfs_wf Bf c hB true) h2
      have := length_le_lam (D.bounded hD) h3
      omega

end FlipNCP.Hardness.Lock
