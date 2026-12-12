import FlipNCP.Hardness.Amplifier.TheoremA

/-!
# The weighted amplifier `A(N; S)` and Lemmas 1–2 (paper: `sec:P:amplifier`, `sec:amp:weights`)

`ampField S N` is the field instance of the paper on `B ⊕ (Fin N × Sw)`, for a base field instance `S`
on `B` whose designated state is gauged to `t ≡ -1` (all `false`). Level `i : Fin N` is the
paper's level `i+1`. With `q = 2N+1`, `Q = q^N`, `μ_i = q^{N-1-i}`, `τ_j = |h_j| + ∑_u|J_{uj}|`:

* base weights `ρ^i_j = 5^i (τ_j + Q)`, the closed form of the paper's recursion
  `ρ^i_j = τ_j + 4∑_{l<i}ρ^l_j + Q`;
* switch weights `ρ'_{a_l} = max(W_l+1, Q)`, `ρ'_{c_l} = μ_l`, `ρ'_{d_l} = max(2W_l+1, Q)`,
  where `W_i = ∑_{y ∈ Low_i} ρ^i_y`;
* `J_{a_i y} = J_{c_i y} = -ρ^i_y`, `J_{d_i y} = 2ρ^i_y` for lower `y`;
  `J_{ac} = 2Nρ'_a + 1`, `J_{cd} = max(2W + 2Nρ'_d, J_{ac} + W + 2Nμ) + 1`,
  `h_a = J_{ac} + W + 1`, `h_c = J_{cd} - J_{ac} - W + μ`, `h_d = 2W + 1 - J_{cd}`.

**Lemma 1 + Lemma 2** (`ampField_sys`): the improving flips of `ampField S N` are exactly the
moves of the rule system `Amp.sys S.sys N`. Hence (`theoremA_field`) Theorem A holds for the
weighted instance. All weights are integers; their bit length is `O(N log N + log max τ)`
and the construction is computable in polynomial time (not formalized).
-/

set_option linter.unusedSectionVars false

open Finset Classical

namespace FlipNCP.Hardness.Amp

variable {B : Type*} [Fintype B] [DecidableEq B]

section Weights
variable (S : Field B) (N : ℕ)

/-- `q = 2N + 1`. -/
def qq : ℤ := 2 * N + 1
/-- `Q = q^N`. -/
def QQ : ℤ := qq N ^ N
/-- `μ_i = q^{N-1-i}`. -/
def mu (i : ℕ) : ℤ := qq N ^ (N - 1 - i)
/-- `τ_j = |h_j| + ∑_u |J_{uj}|`. -/
def tau (j : B) : ℤ := |S.h j| + ∑ u, |S.J u j|
/-- Base weights `ρ^i_j`. -/
def rhoB (i : ℕ) (j : B) : ℤ := 5 ^ i * (tau S j + QQ N)

/-- `W_i`. -/
def Wt : ℕ → ℤ
  | i => (∑ j, rhoB S N i j) +
      ∑ l : Fin i, (max (Wt l + 1) (QQ N) + mu N l + max (2 * Wt l + 1) (QQ N))
termination_by i => i
decreasing_by exact l.isLt

/-- Switch weights `ρ'`. -/
def rhoS (l : ℕ) : Sw → ℤ
  | .a => max (Wt S N l + 1) (QQ N)
  | .c => mu N l
  | .d => max (2 * Wt S N l + 1) (QQ N)

lemma sum_sw {M : Type*} [AddCommMonoid M] (f : Sw → M) : ∑ s, f s = f .a + f .c + f .d := by
  show ∑ s ∈ ({.a, .c, .d} : Finset Sw), f s = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

lemma Wt_eq (i : ℕ) : Wt S N i = (∑ j, rhoB S N i j) + ∑ l : Fin i, ∑ s, rhoS S N l s := by
  rw [Wt]; congr 1; refine Finset.sum_congr rfl fun l _ => ?_
  rw [sum_sw]; rfl

/-- Coefficients `-1, -1, 2` of `a, c, d`. -/
def coef : Sw → ℤ
  | .a => -1
  | .c => -1
  | .d => 2

def Jac (i : ℕ) : ℤ := 2 * N * rhoS S N i .a + 1
def Jcd (i : ℕ) : ℤ :=
  max (2 * Wt S N i + 2 * N * rhoS S N i .d) (Jac S N i + Wt S N i + 2 * N * mu N i) + 1

/-- Couplings inside a group. -/
def intra (i : ℕ) : Sw → Sw → ℤ
  | .a, .c => Jac S N i
  | .c, .a => Jac S N i
  | .c, .d => Jcd S N i
  | .d, .c => Jcd S N i
  | _, _ => 0

/-- Fields of the switches. -/
def hS (i : ℕ) : Sw → ℤ
  | .a => Jac S N i + Wt S N i + 1
  | .c => Jcd S N i - Jac S N i - Wt S N i + mu N i
  | .d => 2 * Wt S N i + 1 - Jcd S N i

/-- **The amplifier `A(N; S)`**, as a field instance. -/
def ampField : Field (AV B N) where
  J x y := match x, y with
    | Sum.inl u, Sum.inl v => S.J u v
    | Sum.inl j, Sum.inr (i, s) => coef s * rhoB S N i j
    | Sum.inr (i, s), Sum.inl j => coef s * rhoB S N i j
    | Sum.inr (i, s), Sum.inr (l, s') =>
        if l < i then coef s * rhoS S N l s'
        else if i < l then coef s' * rhoS S N i s
        else intra S N i s s'
  h x := match x with
    | Sum.inl j => S.h j
    | Sum.inr (i, s) => hS S N i s

lemma ampField_wf (hS : S.Wf) : (ampField S N).Wf := by
  constructor
  · rintro (u | ⟨i, s⟩) (v | ⟨l, s'⟩)
    · exact hS.1 u v
    · rfl
    · rfl
    · simp only [ampField]
      rcases lt_trichotomy l i with h | rfl | h
      · simp [h, not_lt.mpr h.le]
      · cases s <;> cases s' <;> simp [intra]
      · simp [h, not_lt.mpr h.le]
  · rintro (v | ⟨i, s⟩)
    · exact hS.2 v
    · cases s <;> simp [ampField, intra]

end Weights

/-! ### Positivity -/

section Pos
variable (S : Field B) (N : ℕ)

lemma qq_pos : 0 < qq N := by unfold qq; positivity
lemma one_le_qq : 1 ≤ qq N := by unfold qq; omega
lemma QQ_pos : 0 < QQ N := pow_pos (qq_pos N) _
lemma mu_pos (i : ℕ) : 0 < mu N i := pow_pos (qq_pos N) _
lemma tau_nonneg (j : B) : 0 ≤ tau S j := by
  unfold tau; have := Finset.sum_nonneg (fun u (_ : u ∈ univ) => abs_nonneg (S.J u j))
  positivity
lemma QQ_le_rhoB (i : ℕ) (j : B) : QQ N ≤ rhoB S N i j := by
  unfold rhoB
  have h1 : (1 : ℤ) ≤ 5 ^ i := one_le_pow₀ (by norm_num)
  have := tau_nonneg S j
  have := QQ_pos N
  nlinarith
lemma rhoB_pos (i : ℕ) (j : B) : 0 < rhoB S N i j := lt_of_lt_of_le (QQ_pos N) (QQ_le_rhoB S N i j)
lemma rhoS_pos (l : ℕ) (s : Sw) : 0 < rhoS S N l s := by
  cases s
  · exact lt_of_lt_of_le (QQ_pos N) (le_max_right _ _)
  · exact mu_pos N l
  · exact lt_of_lt_of_le (QQ_pos N) (le_max_right _ _)
lemma Wt_nonneg (i : ℕ) : 0 ≤ Wt S N i := by
  rw [Wt_eq]
  have := Finset.sum_nonneg fun j (_ : j ∈ univ) => (rhoB_pos S N i j).le
  have := Finset.sum_nonneg fun (l : Fin i) (_ : l ∈ univ) =>
    Finset.sum_nonneg fun s (_ : s ∈ univ) => (rhoS_pos S N l s).le
  linarith

/-- `Q ≥ q μ_i` for `i < N`. -/
lemma qq_mu_le_QQ {i : ℕ} (hi : i < N) : qq N * mu N i ≤ QQ N := by
  unfold mu QQ
  rw [← pow_succ']
  exact pow_le_pow_right₀ (one_le_qq N) (by omega)

/-- `ρ'_{c_l} = μ_l ≥ q μ_i` for `l < i`. -/
lemma qq_mu_le_mu {l i : ℕ} (hli : l < i) (hi : i < N) : qq N * mu N i ≤ mu N l := by
  unfold mu
  rw [← pow_succ']
  exact pow_le_pow_right₀ (one_le_qq N) (by omega)

lemma qq_mu_le_rhoS {l i : ℕ} (hli : l < i) (hi : i < N) (s : Sw) :
    qq N * mu N i ≤ rhoS S N l s := by
  cases s
  · exact (qq_mu_le_QQ N hi).trans (le_max_right _ _)
  · exact qq_mu_le_mu N hli hi
  · exact (qq_mu_le_QQ N hi).trans (le_max_right _ _)

end Pos

/-! ### Local fields -/

section Fields
variable (S : Field B) (N : ℕ) (σ : Spin (AV B N))

/-- `∑_{y ∈ Low_i} ρ^i_y σ_y = W_i - 2M_i` (as a sum). -/
def lowSum (i : Fin N) : ℤ :=
  (∑ j, rhoB S N i j * sgn (σ (bv j))) +
    ∑ l : Fin N, if l < i then ∑ s, rhoS S N l s * sgn (σ (sw l s)) else 0

/-- `M_i`: the total weight of the `+1` vertices of `Low_i`. -/
def Mlow (i : Fin N) : ℤ :=
  (∑ j, if σ (bv j) then rhoB S N i j else 0) +
    ∑ l : Fin N, if l < i then ∑ s, (if σ (sw l s) then rhoS S N l s else 0) else 0

lemma sum_fin_lt (f : ℕ → ℤ) {k : ℕ} (hk : k ≤ N) :
    (∑ i : Fin N, if (i : ℕ) < k then f i else 0) = ∑ i ∈ range k, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then f i else 0), ← Finset.sum_filter]
  congr 1; ext i; simp only [mem_filter, mem_range]; omega

lemma Wt_fin (i : Fin N) :
    Wt S N i = (∑ j, rhoB S N i j) + ∑ l : Fin N, if l < i then ∑ s, rhoS S N l s else 0 := by
  rw [Wt_eq]; congr 1
  rw [Fin.sum_univ_eq_sum_range (fun l => ∑ s, rhoS S N l s)]
  exact (sum_fin_lt N (fun l => ∑ s, rhoS S N l s) i.isLt.le).symm

lemma sgn_mul_eq (b : Bool) (r : ℤ) : r * sgn b = 2 * (if b then r else 0) - r := by
  cases b <;> simp <;> ring

lemma lowSum_eq (i : Fin N) : lowSum S N σ i = 2 * Mlow S N σ i - Wt S N i := by
  rw [Wt_fin, lowSum, Mlow]
  simp only [sgn_mul_eq]
  have : ∀ l : Fin N, (if l < i then ∑ s, (2 * (if σ (sw l s) then rhoS S N l s else 0) -
      rhoS S N l s) else 0) = 2 * (if l < i then ∑ s, (if σ (sw l s) then rhoS S N l s else 0)
        else 0) - (if l < i then ∑ s, rhoS S N l s else 0) := by
    intro l; split_ifs
    · rw [Finset.sum_sub_distrib, Finset.mul_sum]
    · simp
  rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  ring

lemma Mlow_nonneg (i : Fin N) : 0 ≤ Mlow S N σ i := by
  unfold Mlow
  refine add_nonneg (Finset.sum_nonneg fun j _ => ?_) (Finset.sum_nonneg fun l _ => ?_)
  · split_ifs; exacts [(rhoB_pos S N _ _).le, le_rfl]
  · split_ifs
    · exact Finset.sum_nonneg fun s _ => by split_ifs; exacts [(rhoS_pos S N _ _).le, le_rfl]
    · exact le_rfl

lemma Mlow_le (i : Fin N) : Mlow S N σ i ≤ Wt S N i := by
  have := Mlow_nonneg S N σ i
  have h2 : lowSum S N σ i ≤ Wt S N i := by
    rw [lowSum, Wt_fin]
    refine add_le_add (Finset.sum_le_sum fun j _ => ?_) (Finset.sum_le_sum fun l _ => ?_)
    · have := rhoB_pos S N i j
      rcases sgn_eq_or (σ (bv j)) with h | h <;> rw [h] <;> linarith
    · split_ifs
      · refine Finset.sum_le_sum fun s _ => ?_
        have := rhoS_pos S N l s
        rcases sgn_eq_or (σ (sw l s)) with h | h <;> rw [h] <;> linarith
      · exact le_rfl
  rw [lowSum_eq] at h2; linarith

lemma Mlow_eq_zero (i : Fin N) (h : LowClear σ i) : Mlow S N σ i = 0 := by
  unfold Mlow
  rw [Finset.sum_eq_zero fun j _ => by simp [h.1 j], Finset.sum_eq_zero fun l _ => ?_, add_zero]
  split_ifs with hl
  · exact Finset.sum_eq_zero fun s _ => by simp [h.2 l hl s]
  · rfl

lemma qq_mu_le_Mlow (i : Fin N) (h : ¬ LowClear σ i) : qq N * mu N i ≤ Mlow S N σ i := by
  have hA : 0 ≤ ∑ j, (if σ (bv j) then rhoB S N i j else 0) :=
    Finset.sum_nonneg fun j _ => by split_ifs; exacts [(rhoB_pos S N _ _).le, le_rfl]
  have hB : 0 ≤ ∑ l : Fin N, (if l < i then ∑ s, (if σ (sw l s) then rhoS S N l s else 0)
      else 0) := by
    refine Finset.sum_nonneg fun l _ => ?_
    split_ifs
    · exact Finset.sum_nonneg fun s _ => by split_ifs; exacts [(rhoS_pos S N _ _).le, le_rfl]
    · exact le_rfl
  unfold Mlow
  simp only [LowClear, BaseAtT, LowerOff, not_and_or, not_forall] at h
  rcases h with ⟨j, hj⟩ | ⟨l, hl, s, hs⟩
  · simp only [Bool.not_eq_false] at hj
    have := Finset.single_le_sum (f := fun j => if σ (bv j) then rhoB S N i j else 0)
      (fun j _ => by split_ifs; exacts [(rhoB_pos S N _ _).le, le_rfl]) (mem_univ j)
    simp only [hj, ite_true] at this
    have := (qq_mu_le_QQ N i.isLt).trans (QQ_le_rhoB S N i j)
    linarith
  · simp only [Bool.not_eq_false] at hs
    have h1 := Finset.single_le_sum
      (f := fun l : Fin N => if l < i then ∑ s, (if σ (sw l s) then rhoS S N l s else 0) else 0)
      (fun l _ => by
        split_ifs
        · exact Finset.sum_nonneg fun s _ => by split_ifs; exacts [(rhoS_pos S N _ _).le, le_rfl]
        · exact le_rfl) (mem_univ l)
    have h2 := Finset.single_le_sum (f := fun s => if σ (sw l s) then rhoS S N l s else 0)
      (fun s _ => by split_ifs; exacts [(rhoS_pos S N _ _).le, le_rfl]) (mem_univ s)
    simp only [hl, ite_true, hs] at h1 h2
    have := qq_mu_le_rhoS S N (Fin.lt_def.mp hl) i.isLt s
    linarith

lemma Xab_even (i : Fin N) : ∃ Y, Xab σ i = 2 * Y ∧ -(2 * N : ℤ) ≤ Y ∧ Y ≤ 2 * N := by
  have hx : ∀ k, ∃ y, xv σ k = 2 * y ∧ -2 ≤ y ∧ y ≤ 2 := by
    intro k; rw [xv_eq]
    rcases xf_cases (σ (sw k .a)) (σ (sw k .c)) (σ (sw k .d)) with h | h | h | h | h <;>
      rw [h] <;> [exact ⟨0, by norm_num⟩; exact ⟨1, by norm_num⟩; exact ⟨2, by norm_num⟩;
        exact ⟨-1, by norm_num⟩; exact ⟨-2, by norm_num⟩]
  choose y hy using hx
  refine ⟨∑ k, if i < k then y k else 0, ?_, ?_, ?_⟩
  · rw [Xab, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by split_ifs; exacts [(hy k).1, by ring]
  · have : ∑ _k : Fin N, (-2 : ℤ) ≤ ∑ k, if i < k then y k else 0 :=
      Finset.sum_le_sum fun k _ => by split_ifs; exacts [(hy k).2.1, by norm_num]
    simp at this; linarith
  · have : ∑ k, (if i < k then y k else 0) ≤ ∑ _k : Fin N, (2 : ℤ) :=
      Finset.sum_le_sum fun k _ => by split_ifs; exacts [(hy k).2.2, by norm_num]
    simp at this; linarith

/-- The local field of a switch. -/
lemma phi_sw (i : Fin N) (s : Sw) :
    (ampField S N).phi σ (sw i s) = hS S N i s + coef s * lowSum S N σ i -
      rhoS S N i s * Xab σ i + ∑ s', intra S N i s' s * sgn (σ (sw i s')) := by
  unfold Field.phi
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hl : ∀ l : Fin N, (∑ s', (ampField S N).J (sw l s') (sw i s) * sgn (σ (sw l s'))) =
      coef s * (if l < i then ∑ s', rhoS S N l s' * sgn (σ (sw l s')) else 0) -
        rhoS S N i s * (if i < l then xv σ l else 0) +
        (if l = i then ∑ s', intra S N i s' s * sgn (σ (sw i s')) else 0) := by
    intro l
    rcases lt_trichotomy l i with h | rfl | h
    · simp only [ampField, h, not_lt.mpr h.le, h.ne, ite_true, ite_false]
      rw [Finset.mul_sum]; ring_nf
    · simp [ampField]
    · simp only [ampField, h, not_lt.mpr h.le, h.ne', ite_true, ite_false]
      rw [sum_sw, xv]; cases s <;> simp [coef] <;> ring
  rw [Finset.sum_congr rfl fun l _ => hl l, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq']
  simp only [ampField, mem_univ, ite_true]
  rw [lowSum, Xab, mul_add, Finset.mul_sum]
  simp only [Finset.mul_sum, mul_assoc]; ring

/-- The local field of a base vertex: `φ_j = φ^S_j - ∑_i ρ^i_j x_i`. -/
lemma phi_bv (j : B) :
    (ampField S N).phi σ (bv j) = S.phi (baseOf σ) j - ∑ i : Fin N, rhoB S N i j * xv σ i := by
  unfold Field.phi
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [ampField, baseOf]
  have : ∀ i : Fin N, (∑ s, coef s * rhoB S N i j * sgn (σ (sw i s))) =
      - (rhoB S N i j * xv σ i) := by
    intro i; rw [sum_sw, xv]; simp [coef]; ring
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_neg_distrib]
  ring

end Fields

/-! ### Lemma 1: the switch rules -/

section Lemma1
variable (S : Field B) (N : ℕ) (σ : Spin (AV B N))

lemma Xab_le_zero_iff {i : Fin N} {Y : ℤ} (hX : Xab σ i = 2 * Y) : Xab σ i ≤ 0 ↔ Y ≤ 0 := by
  omega

lemma N_pos (i : Fin N) : (1 : ℤ) ≤ N := by have := i.isLt; omega

/-- (Ra). -/
lemma rule_a (i : Fin N) :
    (pref σ i .a → 0 < (ampField S N).phi σ (sw i .a)) ∧
      (¬ pref σ i .a → (ampField S N).phi σ (sw i .a) < 0) := by
  obtain ⟨Y, hX, hY1, hY2⟩ := Xab_even N σ i
  have hφ : (ampField S N).phi σ (sw i .a) = Jac S N i + Wt S N i + 1 -
      (2 * Mlow S N σ i - Wt S N i) - rhoS S N i .a * (2 * Y) +
        Jac S N i * sgn (σ (sw i .c)) := by
    rw [phi_sw, lowSum_eq, hX, sum_sw]; simp [intra, hS, coef]; ring
  have hM0 := Mlow_nonneg S N σ i
  have hMW := Mlow_le S N σ i
  have hr : Wt S N i + 1 ≤ rhoS S N i .a := le_max_left _ _
  have hr0 := (rhoS_pos S N i .a).le
  have hJ : Jac S N i = 2 * N * rhoS S N i .a + 1 := rfl
  have h1 := mul_le_mul_of_nonneg_left hY2 hr0
  simp only [pref, Xab_le_zero_iff N σ hX]
  rw [hφ]
  cases hc : σ (sw i .c)
  · simp only [sgn_false, Bool.false_eq_true, false_or]
    constructor
    · intro hY; have := mul_nonpos_of_nonneg_of_nonpos hr0 hY; linarith
    · intro hY
      have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ Y by omega) hr0
      linarith
  · simp only [sgn_true, true_or, not_true_eq_false, IsEmpty.forall_iff, and_true,
      forall_const]
    linarith

/-- (Rc). -/
lemma rule_c (i : Fin N) :
    (pref σ i .c → 0 < (ampField S N).phi σ (sw i .c)) ∧
      (¬ pref σ i .c → (ampField S N).phi σ (sw i .c) < 0) := by
  obtain ⟨Y, hX, hY1, hY2⟩ := Xab_even N σ i
  have hφ : (ampField S N).phi σ (sw i .c) = Jcd S N i - Jac S N i - Wt S N i + mu N i -
      (2 * Mlow S N σ i - Wt S N i) - mu N i * (2 * Y) +
        Jac S N i * sgn (σ (sw i .a)) + Jcd S N i * sgn (σ (sw i .d)) := by
    rw [phi_sw, lowSum_eq, hX, sum_sw]; simp [intra, hS, coef, rhoS]; ring
  have hM0 := Mlow_nonneg S N σ i
  have hMW := Mlow_le S N σ i
  have hμ := mu_pos N i
  have hN := N_pos N i
  have hra : QQ N ≤ rhoS S N i .a := le_max_right _ _
  have hqμ := qq_mu_le_QQ N i.isLt
  have hr0 := (rhoS_pos S N i .a).le
  have hJ : Jac S N i = 2 * N * rhoS S N i .a + 1 := rfl
  have hJcd : Jac S N i + Wt S N i + 2 * N * mu N i + 1 ≤ Jcd S N i := by
    unfold Jcd; have := le_max_right (2 * Wt S N i + 2 * N * rhoS S N i .d)
      (Jac S N i + Wt S N i + 2 * N * mu N i); linarith
  have hq : qq N = 2 * N + 1 := rfl
  rw [hq] at hqμ
  have h1 := mul_le_mul_of_nonneg_left hY2 hμ.le
  have h2 := mul_le_mul_of_nonneg_left hY1 hμ.le
  have h3 := mul_le_mul_of_nonneg_right hN hr0
  simp only [pref, Xab_le_zero_iff N σ hX]
  rw [hφ]
  cases hd : σ (sw i .d)
  · simp only [sgn_false, Bool.false_eq_true, false_or]
    cases ha : σ (sw i .a)
    · simp only [sgn_false, Bool.false_eq_true, false_and, IsEmpty.forall_iff, true_and,
        not_false_eq_true, forall_const]
      nlinarith
    · simp only [sgn_true, true_and]
      by_cases hL : LowClear σ i
      · rw [Mlow_eq_zero S N σ i hL]
        simp only [hL, and_true]
        constructor
        · intro hY; have := mul_nonpos_of_nonneg_of_nonpos hμ.le hY; linarith
        · intro hY
          have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ Y by omega) hμ.le
          linarith
      · have := qq_mu_le_Mlow S N σ i hL
        rw [hq] at this
        simp only [hL, and_false, IsEmpty.forall_iff, not_false_eq_true, forall_const, true_and]
        nlinarith
  · simp only [sgn_true, true_or, not_true_eq_false, IsEmpty.forall_iff, and_true,
      forall_const]
    rcases sgn_eq_or (σ (sw i .a)) with h | h <;> rw [h] <;> nlinarith

/-- (Rd). -/
lemma rule_d (i : Fin N) :
    (pref σ i .d → 0 < (ampField S N).phi σ (sw i .d)) ∧
      (¬ pref σ i .d → (ampField S N).phi σ (sw i .d) < 0) := by
  obtain ⟨Y, hX, hY1, hY2⟩ := Xab_even N σ i
  have hφ : (ampField S N).phi σ (sw i .d) = 2 * Wt S N i + 1 - Jcd S N i +
      2 * (2 * Mlow S N σ i - Wt S N i) - rhoS S N i .d * (2 * Y) +
        Jcd S N i * sgn (σ (sw i .c)) := by
    rw [phi_sw, lowSum_eq, hX, sum_sw]; simp [intra, hS, coef] <;> ring
  have hM0 := Mlow_nonneg S N σ i
  have hMW := Mlow_le S N σ i
  have hr : 2 * Wt S N i + 1 ≤ rhoS S N i .d := le_max_left _ _
  have hr0 := (rhoS_pos S N i .d).le
  have hJcd : 2 * Wt S N i + 2 * N * rhoS S N i .d + 1 ≤ Jcd S N i := by
    unfold Jcd; have := le_max_left (2 * Wt S N i + 2 * N * rhoS S N i .d)
      (Jac S N i + Wt S N i + 2 * N * mu N i); linarith
  have h1 := mul_le_mul_of_nonneg_left hY1 hr0
  simp only [pref, Xab_le_zero_iff N σ hX]
  rw [hφ]
  cases hc : σ (sw i .c)
  · simp only [sgn_false, Bool.false_eq_true, false_and, IsEmpty.forall_iff, not_false_eq_true,
      forall_const, true_and]
    linarith
  · simp only [sgn_true, true_and]
    constructor
    · intro hY; have := mul_nonpos_of_nonneg_of_nonpos hr0 hY; linarith
    · intro hY
      have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ Y by omega) hr0
      linarith

lemma rule_sw (i : Fin N) (s : Sw) :
    (pref σ i s → 0 < (ampField S N).phi σ (sw i s)) ∧
      (¬ pref σ i s → (ampField S N).phi σ (sw i s) < 0) := by
  cases s
  exacts [rule_a S N σ i, rule_c S N σ i, rule_d S N σ i]

/-- **Lemma 1** (switch rules), as flip systems; in particular a switch's field is never `0`. -/
lemma ampField_sys_sw (i : Fin N) (s : Sw) :
    (ampField S N).sys σ (sw i s) ↔ sys S.sys N σ (sw i s) := by
  rw [sys_sw_iff]
  obtain ⟨h1, h2⟩ := rule_sw S N σ i s
  unfold Field.sys
  by_cases hp : pref σ i s
  · have := h1 hp
    cases σ (sw i s) <;> simp [hp] <;> linarith
  · have := h2 hp
    cases σ (sw i s) <;> simp [hp] <;> linarith

end Lemma1

/-! ### Lemma 2: the base rule -/

section Lemma2
variable (S : Field B) (N : ℕ) (σ : Spin (AV B N))

lemma abs_phi_le_tau (τ : Spin B) (j : B) : |S.phi τ j| ≤ tau S j := by
  unfold Field.phi tau
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans ?_))
  exact Finset.sum_le_sum fun u _ => by rw [abs_mul, abs_sgn, mul_one]

lemma geom4 (k : ℕ) : ∑ i ∈ range k, 4 * (5 : ℤ) ^ i = 5 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

lemma abs_xv_le (i : Fin N) : |xv σ i| ≤ 4 := by
  rw [xv_eq]
  rcases xf_cases (σ (sw i .a)) (σ (sw i .c)) (σ (sw i .d)) with h | h | h | h | h <;>
    rw [h] <;> norm_num

/-- Below a top level `k`, the base vertex's field is dominated by level `k`. -/
lemma phi_bv_top (j : B) {k : Fin N} (hk : ∀ l, k < l → xv σ l = 0) :
    ∃ r, (ampField S N).phi σ (bv j) = S.phi (baseOf σ) j - rhoB S N k j * xv σ k - r ∧
      |r| ≤ (5 ^ (k : ℕ) - 1) * (tau S j + QQ N) := by
  refine ⟨∑ i : Fin N, if i < k then rhoB S N i j * xv σ i else 0, ?_, ?_⟩
  · rw [phi_bv]
    have : ∀ i : Fin N, rhoB S N i j * xv σ i = (if i < k then rhoB S N i j * xv σ i else 0) +
        (if i = k then rhoB S N k j * xv σ k else 0) := by
      intro i
      rcases lt_trichotomy i k with h | rfl | h
      · simp [h, h.ne]
      · simp
      · simp [hk i h, not_lt.mpr h.le, h.ne']
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [mem_univ, ite_true]; ring
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i : Fin N, |if i < k then rhoB S N i j * xv σ i else 0| ≤
        if (i : ℕ) < k then 4 * 5 ^ (i : ℕ) * (tau S j + QQ N) else 0 := by
      intro i
      by_cases h : i < k
      · rw [ite_cond_eq_true _ _ (eq_true h), ite_cond_eq_true _ _ (eq_true (Fin.lt_def.mp h)), abs_mul, abs_of_pos (rhoB_pos S N _ _)]
        have := abs_xv_le N σ i
        have := rhoB_pos S N i j
        unfold rhoB at *; nlinarith
      · rw [ite_cond_eq_false _ _ (eq_false h), ite_cond_eq_false _ _ (eq_false (fun h' => h (Fin.lt_def.mpr h')))]; simp
    refine (Finset.sum_le_sum fun i _ => this i).trans (le_of_eq ?_)
    rw [sum_fin_lt N (fun i => 4 * 5 ^ i * (tau S j + QQ N)) k.isLt.le, ← Finset.sum_mul,
      geom4]

lemma phi_bv_neg_of_pushDown (h : PushDown σ) (j : B) : (ampField S N).phi σ (bv j) < 0 := by
  obtain ⟨k, hk, ha⟩ := h
  obtain ⟨r, hφ, hr⟩ := phi_bv_top S N σ j ha
  have hx : 2 ≤ xv σ k := by
    rw [xv_eq] at hk ⊢
    rcases xf_cases (σ (sw k .a)) (σ (sw k .c)) (σ (sw k .d)) with h | h | h | h | h <;>
      omega
  have h1 := abs_phi_le_tau S (baseOf σ) j
  have h2 := neg_abs_le r
  have h3 := le_abs_self (S.phi (baseOf σ) j)
  have h4 := mul_le_mul_of_nonneg_left hx (rhoB_pos S N k j).le
  have := QQ_pos N
  have := tau_nonneg S j
  have h5 : (0 : ℤ) < 5 ^ (k : ℕ) := by positivity
  have hρ : rhoB S N k j = 5 ^ (k : ℕ) * (tau S j + QQ N) := rfl
  have hr' : |r| ≤ rhoB S N k j - tau S j - QQ N := by rw [hρ]; linarith
  have := rhoB_pos S N k j
  rw [hφ]; linarith

lemma phi_bv_pos_of_pushUp (h : PushUp σ) (j : B) : 0 < (ampField S N).phi σ (bv j) := by
  obtain ⟨k, hk, ha⟩ := h
  obtain ⟨r, hφ, hr⟩ := phi_bv_top S N σ j ha
  have hx : xv σ k ≤ -2 := by
    rw [xv_eq] at hk ⊢
    rcases xf_cases (σ (sw k .a)) (σ (sw k .c)) (σ (sw k .d)) with h | h | h | h | h <;>
      omega
  have h1 := abs_phi_le_tau S (baseOf σ) j
  have h2 := le_abs_self r
  have h3 := neg_abs_le (S.phi (baseOf σ) j)
  have h4 := mul_le_mul_of_nonneg_left hx (rhoB_pos S N k j).le
  have := QQ_pos N
  have := tau_nonneg S j
  have h5 : (0 : ℤ) < 5 ^ (k : ℕ) := by positivity
  have hρ : rhoB S N k j = 5 ^ (k : ℕ) * (tau S j + QQ N) := rfl
  have hr' : |r| ≤ rhoB S N k j - tau S j - QQ N := by rw [hρ]; linarith
  have := rhoB_pos S N k j
  rw [hφ]; linarith

lemma phi_bv_of_allOff (h : AllOff σ) (j : B) :
    (ampField S N).phi σ (bv j) = S.phi (baseOf σ) j := by
  rw [phi_bv]; simp [h _]

/-- **Lemma 2** (base rule), as flip systems. -/
lemma ampField_sys_bv (j : B) : (ampField S N).sys σ (bv j) ↔ sys S.sys N σ (bv j) := by
  unfold Field.sys
  rcases allOff_or_push σ with h | h | h
  · rw [sys_bv_of_allOff h, phi_bv_of_allOff S N σ h]; rfl
  · rw [sys_bv_of_pushDown h]
    have := phi_bv_neg_of_pushDown S N σ h j
    cases σ (bv j) <;> simp <;> linarith
  · rw [sys_bv_of_pushUp h]
    have := phi_bv_pos_of_pushUp S N σ h j
    cases σ (bv j) <;> simp <;> linarith

end Lemma2

/-- **Lemmas 1 and 2.** The improving flips of the weighted amplifier `A(N; S)` are exactly
the moves of the rule system. -/
theorem ampField_sys (S : Field B) (N : ℕ) (σ : Spin (AV B N)) (v : AV B N) :
    (ampField S N).sys σ v ↔ sys S.sys N σ v := by
  rcases v with j | ⟨i, s⟩
  exacts [ampField_sys_bv S N σ j, ampField_sys_sw S N σ i s]

lemma lam_congr {V : Type*} [DecidableEq V] {R R' : FlipSys V} (h : ∀ σ v, R σ v ↔ R' σ v) : lam R = lam R' := by
  unfold lam runLengths; simp_rw [isRun_congr h]

/-- **Theorem A** (field model). For a well-formed base field instance `S` with designated
state `t ≡ -1` (gauge; the general case is a relabelling `σ_j ↦ -t_jσ_j` of the base),
`2^N L_t(S) ≤ Λ_any(A(N;S)) ≤ 7^N(|S|+1) + 2^N(L_t(S) + |S|) + Λ_any(S)`. -/
theorem theoremA_field (S : Field B) (hS : S.Wf) (N : ℕ) :
    2 ^ N * lamFrom S.sys tB ≤ lam (ampField S N).sys ∧
      lam (ampField S N).sys ≤ 7 ^ N * (Fintype.card B + 1) +
        2 ^ N * (lamFrom S.sys tB + Fintype.card B) + lam S.sys := by
  have h : lam (ampField S N).sys = lam (sys S.sys N) := lam_congr (ampField_sys S N)
  rw [h]
  exact theoremA_rules (S.bounded hS)

end FlipNCP.Hardness.Amp
