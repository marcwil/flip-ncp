import FlipNCP.Hardness.GroundVertex
import FlipNCP.Hardness.Amplifier.Weights
import FlipNCP.Hardness.IndepSet
import FlipNCP.Hardness.LockAny

/-!
# Theorems C and D: the gap (paper: `thm:P-pspace`, `prop:P-np`)

Parameters: `N = 10` amplifier levels, a counter with `N' = b + 40` levels (`|D| = 4N'`), so
`|S| = b + 1 + 4N' = 5b + 161`, and `T = 2^{N+N'} = 2^{b+50}`. The final instance is
`G = (A(10; S)).toCut Ω` (Theorem A, then Lemma M).

* `gap_arith`: the no-instance arithmetic `2[7^{10}(|S|+1) + 2^{10}(L_t + |S|) + Λ] + 1 <
  2^{b+48} = T/4` for `L_t ≤ 2^b`, `Λ ≤ 5·2^b + 20·2^{N'} + 4N' + 1`.
* `gap_of_base`: for any base `S` with `|S| = 5b+161`: `L_t(S) ≥ 2^{N'}` gives `Λ(G) ≥ T`;
  `L_t(S) ≤ 2^b` and the bound on `Λ_any(S)` give `Λ(G) < T/4`.
* `theoremC_gap` (lock of Theorem B) and `theoremD_gap` (Independent Set lock).

`theoremC_gap_of` / `theoremD_gap_of` take an abstract counter `D` with the properties
`LemmaEightLower D N'` (`2^{N'} ≤ L_t(D)`), `LemmaEightUpper D N'` (`Λ_any(D) ≤ 10·2^{N'}`) and
`LockAnyBound S D b` (`Λ_any(S) ≤ 5·2^b + 2Λ_any(D) + |D| + 1`, Theorem B.3).
`theoremC_gap` / `theoremD_gap` instantiate them with the concrete counter `counter (b+40)`
(`FlipNCP/Hardness/Counter.lean`), for which all three are proved (`lemmaEightLower`,
`lemmaEightUpper`, `lockAnyBound_B`, `lockAnyBound_D`; the last uses `λ_min ≥ k`, which holds
for `k ≤ n₀`).

Proposition H (PSPACE-hardness of flip-reachability, cited from Tscheuschner's thesis) is a
complexity-theoretic statement and is not formalized. `theoremC_gap` is the combinatorial
content of Theorem C: the map `(B, v) ↦ (G, T)` is a gap reduction from flip-reachability to
"`Λ ≥ T` versus `Λ < T/4`". With Proposition H and polynomial-time computability of the map
(not formalized) this gives PSPACE-hardness. `theoremD_gap` is the same for Independent Set,
which gives NP-hardness without the thesis.
-/

set_option linter.unusedSectionVars false

open Finset

namespace FlipNCP.Hardness

/-- Lemma 8, lower bound (hypothesis). -/
def LemmaEightLower {VD : Type*} [Fintype VD] [DecidableEq VD] (D : Field VD) (N' : ℕ) : Prop :=
  2 ^ N' ≤ lamFrom D.sys t0
/-- Lemma 8, upper bound (hypothesis). -/
def LemmaEightUpper {VD : Type*} [Fintype VD] [DecidableEq VD] (D : Field VD) (N' : ℕ) : Prop :=
  lam D.sys ≤ 10 * 2 ^ N'
/-- Theorem B.3 (hypothesis): `Λ_any(S) ≤ 5·2^b + 2Λ_any(D) + |D| + 1`. -/
def LockAnyBound {VS VD : Type*} [Fintype VS] [DecidableEq VS] [Fintype VD] [DecidableEq VD]
    (S : Field VS) (D : Field VD) (b : ℕ) : Prop :=
  lam S.sys ≤ 5 * 2 ^ b + 2 * lam D.sys + Fintype.card VD + 1

/-- The arithmetic of Theorem C. -/
lemma gap_arith (b L Λ : ℕ) (hL : L ≤ 2 ^ b)
    (hΛ : Λ ≤ 5 * 2 ^ b + 20 * 2 ^ (b + 40) + 4 * (b + 40) + 1) :
    2 * (7 ^ 10 * ((5 * b + 161) + 1) + 2 ^ 10 * (L + (5 * b + 161)) + Λ) + 1 < 2 ^ (b + 48) := by
  have hb : b < 2 ^ b := Nat.lt_two_pow_self
  have h40 : (2 : ℕ) ^ (b + 40) = 2 ^ 40 * 2 ^ b := by rw [pow_add]; ring
  have h48 : (2 : ℕ) ^ (b + 48) = 2 ^ 48 * 2 ^ b := by rw [pow_add]; ring
  rw [h40] at hΛ; rw [h48]
  norm_num at hΛ ⊢
  omega

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- The final Max-Cut instance: `A(10; S)` realised with a ground vertex. -/
def finalCut (S : Field B) (Ω : ℤ) : Field (Amp.AV B 10 ⊕ Bool) := (Amp.ampField S 10).toCut Ω

/-- The gap, for an arbitrary base `S` with `|S| = 5b + 161`. -/
theorem gap_of_base (S : Field B) (hS : S.Wf) (b : ℕ) (hcard : Fintype.card B = 5 * b + 161)
    {Ω : ℤ} (hΩ : ∑ v, |(Amp.ampField S 10).h v| < Ω) :
    (2 ^ (b + 40) ≤ lamFrom S.sys t0 → 2 ^ (b + 50) ≤ lam (finalCut S Ω).sys) ∧
      (lamFrom S.sys t0 ≤ 2 ^ b →
        lam S.sys ≤ 5 * 2 ^ b + 20 * 2 ^ (b + 40) + 4 * (b + 40) + 1 →
        lam (finalCut S Ω).sys < 2 ^ (b + 48)) := by
  obtain ⟨hA1, hA2⟩ := Amp.theoremA_field S hS 10
  obtain ⟨hM1, hM2⟩ := Field.lemmaM _ (Amp.ampField_wf S 10 hS) hΩ
  change 2 ^ 10 * lamFrom S.sys t0 ≤ _ at hA1
  change _ ≤ _ + 2 ^ 10 * (lamFrom S.sys t0 + _) + _ at hA2
  rw [hcard] at hA2
  unfold finalCut
  refine ⟨fun hy => ?_, fun hL hΛ => ?_⟩
  · have : 2 ^ (b + 50) = 2 ^ 10 * 2 ^ (b + 40) := by rw [← pow_add]; ring_nf
    rw [this]; exact (Nat.mul_le_mul_left _ hy).trans (hA1.trans hM1)
  · have := gap_arith b _ _ hL hΛ
    omega

/-! ### Theorem C: the lock of Theorem B -/

section TheoremC
variable {VB VD : Type*} [Fintype VB] [DecidableEq VB] [Fintype VD] [DecidableEq VD]

/-- **Theorem C** (combinatorial core). Let `B` be a base instance with `b` vertices and
designated vertex `v`, and `D` a counter with `4(b+40)` vertices satisfying Lemma 8; assume
Theorem B.3 for the lock. Then `G = finalCut (lockB B D v) Ω` has `Λ(G) ≥ 2^{b+50} = T` if
some improving run of `B` from `t0` flips `v`, and `Λ(G) < 2^{b+48} = T/4` otherwise. -/
theorem theoremC_gap_of (B : Field VB) (hB : B.Wf) (D : Field VD) (hD : D.Wf) (v : VB)
    (hcardD : Fintype.card VD = 4 * (Fintype.card VB + 40))
    (hL8lo : LemmaEightLower D (Fintype.card VB + 40))
    (hL8up : LemmaEightUpper D (Fintype.card VB + 40))
    (hB3 : LockAnyBound (Lock.lockB B D v) D (Fintype.card VB))
    {Ω : ℤ} (hΩ : ∑ x, |(Amp.ampField (Lock.lockB B D v) 10).h x| < Ω) :
    ((∃ ws, IsRun B.sys t0 ws ∧ v ∈ ws) →
        2 ^ (Fintype.card VB + 50) ≤ lam (finalCut (Lock.lockB B D v) Ω).sys) ∧
      ((∀ ws, IsRun B.sys t0 ws → v ∉ ws) →
        lam (finalCut (Lock.lockB B D v) Ω).sys < 2 ^ (Fintype.card VB + 48)) := by
  set b := Fintype.card VB
  have hS := Lock.lock_wf _ _ (fun u => if u = v then 1 else 0) 0 (Lock.scale3_wf B hB) hD
  have hcard : Fintype.card (Lock.LV VB VD) = 5 * b + 161 := by
    simp only [Lock.LV, Fintype.card_sum, Fintype.card_option, hcardD]; ring
  obtain ⟨hyes, hno⟩ := gap_of_base (Lock.lockB B D v) hS b hcard hΩ
  refine ⟨fun h => hyes ?_, fun h => hno ?_ ?_⟩
  · have := Lock.lockB_flip hB hD h; unfold LemmaEightLower at hL8lo; omega
  · exact (Lock.lockB_noflip_two_pow hB h).le
  · unfold LockAnyBound at hB3; unfold LemmaEightUpper at hL8up; rw [hcardD] at hB3; omega

end TheoremC

/-! ### Theorem D: the Independent Set lock -/

section TheoremD
variable {V VD : Type*} [Fintype V] [DecidableEq V] [Fintype VD] [DecidableEq VD]

/-- **Theorem D** (combinatorial core). For a graph `G₀` on `n₀` vertices and `k`, with a
counter `D` on `4(n₀+40)` vertices satisfying Lemma 8, and Theorem B.3 for the lock (whose
proof needs `λ_min ≥ k`, see `Lock.lockD_ast_pos`): `Λ ≥ 2^{n₀+50} = T` if `α(G₀) ≥ k`, and
`Λ < 2^{n₀+48} = T/4` if `α(G₀) < k`. -/
theorem theoremD_gap_of (G₀ : SimpleGraph V) [DecidableRel G₀.Adj] (k : ℕ) (D : Field VD)
    (hD : D.Wf) (hcardD : Fintype.card VD = 4 * (Fintype.card V + 40))
    (hL8lo : LemmaEightLower D (Fintype.card V + 40))
    (hL8up : LemmaEightUpper D (Fintype.card V + 40))
    (hB3 : LockAnyBound (Lock.lockD G₀ D k) D (Fintype.card V))
    {Ω : ℤ} (hΩ : ∑ x, |(Amp.ampField (Lock.lockD G₀ D k) 10).h x| < Ω) :
    ((∃ I, Lock.IsIndep G₀ I ∧ k ≤ I.card) →
        2 ^ (Fintype.card V + 50) ≤ lam (finalCut (Lock.lockD G₀ D k) Ω).sys) ∧
      ((∀ I, Lock.IsIndep G₀ I → I.card < k) →
        lam (finalCut (Lock.lockD G₀ D k) Ω).sys < 2 ^ (Fintype.card V + 48)) := by
  set b := Fintype.card V
  have hS := Lock.lock_wf _ _ (fun _ => 1) ((b : ℤ) - 2 * k + 1) (Lock.isField_wf G₀) hD
  have hcard : Fintype.card (Lock.LV V VD) = 5 * b + 161 := by
    simp only [Lock.LV, Fintype.card_sum, Fintype.card_option, hcardD]; ring
  obtain ⟨hyes, hno⟩ := gap_of_base (Lock.lockD G₀ D k) hS b hcard hΩ
  refine ⟨fun ⟨I, hI, hk⟩ => hyes ?_, fun h => hno ?_ ?_⟩
  · have := Lock.lockD_IS hD hI hk; unfold LemmaEightLower at hL8lo; omega
  · exact (Lock.lockD_noIS h).trans (Nat.lt_two_pow_self).le
  · unfold LockAnyBound at hB3; unfold LemmaEightUpper at hL8up; rw [hcardD] at hB3; omega

end TheoremD

/-! ### Discharging the hypotheses with the concrete counter `D(N',1)` -/

/-- Lemma 8, lower bound, for `N' ≥ 1`. (For `N' = 0` it is false: `D(0)` is empty and
`L_t = 0 < 1 = 2^0`.) -/
theorem lemmaEightLower {n : ℕ} (hn : 1 ≤ n) : LemmaEightLower (counter n) n := by
  have := counter_lower n
  have h : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
  have : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  unfold LemmaEightLower; omega

/-- Lemma 8, upper bound. -/
theorem lemmaEightUpper (n : ℕ) : LemmaEightUpper (counter n) n := by
  have := counter_upper n; unfold LemmaEightUpper; omega

section Discharge
variable {VB V : Type*} [Fintype VB] [DecidableEq VB] [Fintype V] [DecidableEq V]

/-- **Theorem B.3** for the lock of Theorem B, with any well-formed counter. -/
theorem lockAnyBound_B {VD : Type*} [Fintype VD] [DecidableEq VD] (B : Field VB) (hB : B.Wf)
    (D : Field VD) (hD : D.Wf) (v : VB) : LockAnyBound (Lock.lockB B D v) D (Fintype.card VB) := by
  unfold LockAnyBound Lock.lockB
  refine Lock.lock_lam_le (Lock.scale3_wf B hB) hD fun j => ?_
  have h1 := Counter.one_le_lamD D j
  have : (∑ u, |(fun u => if u = v then (1 : ℤ) else 0) u|) = 1 := by
    simp only [apply_ite, abs_one, abs_zero]; simp
  rw [this]; linarith

/-- **Theorem B.3** for the Independent Set lock, when every `λ_j ≥ k`. -/
theorem lockAnyBound_D {VD : Type*} [Fintype VD] [DecidableEq VD] (G₀ : SimpleGraph V)
    [DecidableRel G₀.Adj] (k : ℕ) (D : Field VD) (hD : D.Wf) (hlam : ∀ j, (k : ℤ) ≤ Lock.lamD D j) :
    LockAnyBound (Lock.lockD G₀ D k) D (Fintype.card V) := by
  unfold LockAnyBound Lock.lockD
  refine Lock.lock_lam_le (Lock.isField_wf G₀) hD fun j => ?_
  have := hlam j
  simp only [abs_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  linarith

/-- `λ_min(D(N')) ≥ k` for `k ≤ N'`. -/
lemma counter_lamD_ge {n k : ℕ} (hk : k ≤ n) (j : CV n) : (k : ℤ) ≤ Lock.lamD (counter n) j := by
  have h1 := counter_lamD n j
  have h2 : 1 + (n : ℤ) * 2 ≤ (1 + 2) ^ n := one_add_mul_le_pow (by norm_num) n
  have : (k : ℤ) ≤ n := by exact_mod_cast hk
  norm_num at h2; linarith

/-- **Theorem C** (combinatorial core), with the concrete counter `D(b+40, 1)`: the map
`(B, v) ↦ finalCut (lockB B D v) Ω` is a gap reduction from flip-reachability (from `t0`) to
"`Λ ≥ 2^{b+50} = T`" versus "`Λ < 2^{b+48} = T/4`". With Proposition H (not formalized) and
polynomial-time computability (not formalized) this gives PSPACE-hardness. -/
theorem theoremC_gap (B : Field VB) (hB : B.Wf) (v : VB) {Ω : ℤ}
    (hΩ : ∑ x, |(Amp.ampField (Lock.lockB B (counter (Fintype.card VB + 40)) v) 10).h x| < Ω) :
    ((∃ ws, IsRun B.sys t0 ws ∧ v ∈ ws) → 2 ^ (Fintype.card VB + 50) ≤
        lam (finalCut (Lock.lockB B (counter (Fintype.card VB + 40)) v) Ω).sys) ∧
      ((∀ ws, IsRun B.sys t0 ws → v ∉ ws) →
        lam (finalCut (Lock.lockB B (counter (Fintype.card VB + 40)) v) Ω).sys <
          2 ^ (Fintype.card VB + 48)) :=
  theoremC_gap_of B hB _ (counter_wf _) v (card_CV _) (lemmaEightLower (by omega))
    (lemmaEightUpper _) (lockAnyBound_B B hB _ (counter_wf _) v) hΩ

/-- **Theorem D** (combinatorial core), with the concrete counter `D(n₀+40, 1)`, for
`k ≤ n₀` (for `k > n₀` the Independent Set instance is trivially a no-instance). -/
theorem theoremD_gap (G₀ : SimpleGraph V) [DecidableRel G₀.Adj] (k : ℕ)
    (hk : k ≤ Fintype.card V) {Ω : ℤ}
    (hΩ : ∑ x, |(Amp.ampField (Lock.lockD G₀ (counter (Fintype.card V + 40)) k) 10).h x| < Ω) :
    ((∃ I, Lock.IsIndep G₀ I ∧ k ≤ I.card) → 2 ^ (Fintype.card V + 50) ≤
        lam (finalCut (Lock.lockD G₀ (counter (Fintype.card V + 40)) k) Ω).sys) ∧
      ((∀ I, Lock.IsIndep G₀ I → I.card < k) →
        lam (finalCut (Lock.lockD G₀ (counter (Fintype.card V + 40)) k) Ω).sys <
          2 ^ (Fintype.card V + 48)) :=
  theoremD_gap_of G₀ k _ (counter_wf _) (card_CV _) (lemmaEightLower (by omega))
    (lemmaEightUpper _)
    (lockAnyBound_D G₀ k _ (counter_wf _) (counter_lamD_ge (by omega))) hΩ

end Discharge

end FlipNCP.Hardness
