import FlipNCP.Hardness.Gauge

/-!
# Explicit size bounds for the final instance

`WB F X`: every `|J_{uv}|` and every `|h_v|` is at most `X`.

* Counter: `RR (counter n) = 9^n - 1` (`RR_counter`, so `λ_j ≤ 9^n - 1`), and every weight of
  `D(n+1)` is at most `9^n` (`counter_wb_succ`). The paper's "weights of `D` are at most
  `9^{N'}`" (`lem:counter`) holds; the sharp bound is `9^{N'-1}` (the top `aa'` edge has exactly this weight).
* Lock: `WB Bf X` gives `WB (lock Bf D c κ) (X + 2R_D + |κ| + 1)` (`lock_wb`).
* Amplifier: `WB S X` gives `WB (ampField S N) (ampBound N |S| X)` (`amp_wb`).
* Ground vertex: `WB S X` gives `WB (S.toCut Ω) (X + |Ω|)` (`toCut_wb`), and the explicit choice
  `Ω* = ∑_v |h_v| + 1` (`omegaStar`) is at most `|V|·X + 1`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace FlipNCP.Hardness

open Lock

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All couplings and fields are at most `X` in absolute value. -/
def WB (F : Field V) (X : ℤ) : Prop := (∀ u v, |F.J u v| ≤ X) ∧ ∀ v, |F.h v| ≤ X

/-! ### The counter -/

namespace Counter

variable (S : Field V)

lemma lamD_ext_top_eq (x : Top) :
    lamD (ext S) (.inr x) = if x = .a ∨ x = .b then 2 * RR S + 2 else RR S + 2 := by
  have hR : 0 ≤ RR S := Finset.sum_nonneg fun j _ => lamD_nonneg S j
  have hsum : ∑ j, |lamD S j| = RR S :=
    Finset.sum_congr rfl fun j _ => abs_of_nonneg (lamD_nonneg S j)
  have habs : |-1 + -RR S| = RR S + 1 := by rw [abs_of_nonpos (by linarith)]; ring
  unfold lamD
  rw [Fintype.sum_sum_type, sum_top]
  cases x <;> simp [ext, abs_neg, hsum, habs] <;> ring

lemma RR_ext : RR (ext S) = 9 * RR S + 8 := by
  unfold RR
  rw [Fintype.sum_sum_type, sum_top]
  simp only [lamD_ext_old, lamD_ext_top_eq]
  simp [← Finset.mul_sum]; unfold RR; ring

lemma lamD_le_RR (j : V) : lamD S j ≤ RR S :=
  Finset.single_le_sum (fun j _ => lamD_nonneg S j) (mem_univ j)

lemma abs_J_le_lamD (u j : V) : |S.J u j| ≤ lamD S j := by
  have := Finset.single_le_sum (fun u (_ : u ∈ univ) => abs_nonneg (S.J u j)) (mem_univ u)
  have := abs_nonneg (S.h j)
  unfold lamD; linarith

/-- One counter level: all new weights are at most `R + 1`. -/
lemma ext_wb {X : ℤ} (h : WB S X) (hX : 0 ≤ X) : WB (ext S) (max X (RR S + 1)) := by
  have hR : 0 ≤ RR S := Finset.sum_nonneg fun j _ => lamD_nonneg S j
  have hl : ∀ j, |lamD S j| ≤ max X (RR S + 1) := fun j => by
    rw [abs_of_nonneg (lamD_nonneg S j)]
    exact le_max_of_le_right (by linarith [lamD_le_RR S j])
  have hRa : |RR S + 1| ≤ max X (RR S + 1) := by
    rw [abs_of_nonneg (by linarith)]; exact le_max_right _ _
  have h0 : |(0:ℤ)| ≤ max X (RR S + 1) := by simpa using le_max_of_le_left hX
  have hn : ∀ j, |-lamD S j| ≤ max X (RR S + 1) := fun j => by rw [abs_neg]; exact hl j
  have hRn : |-(RR S + 1)| ≤ max X (RR S + 1) := by rw [abs_neg]; exact hRa
  constructor
  · rintro (u | x) (u' | y)
    · exact (h.1 u u').trans (le_max_left _ _)
    · cases y
      · exact hn u
      · exact h0
      · exact hl u
      · exact h0
    · cases x
      · exact hn u'
      · exact h0
      · exact hl u'
      · exact h0
    · cases x <;> cases y
      all_goals first | exact hRn | exact h0
  · rintro (u | x)
    · exact (h.2 u).trans (le_max_left _ _)
    · exact h0

end Counter

open Counter

lemma RR_counter (n : ℕ) : RR (counter n) = 9 ^ n - 1 := by
  induction n with
  | zero => show ∑ j : CV 0, lamD (counter 0) j = _; simp; rfl
  | succ n ih =>
    have h : RR (counter (n + 1)) = RR (ext (counter n)) := rfl
    rw [h, RR_ext, ih, pow_succ]; ring

lemma counter_wb (n : ℕ) : WB (counter n) (9 ^ n) := by
  induction n with
  | zero => exact ⟨fun u => u.elim, fun u => u.elim⟩
  | succ n ih =>
    have := ext_wb (counter n) ih (by positivity)
    rw [RR_counter, sub_add_cancel, max_self] at this
    have h9 : (9:ℤ) ^ n ≤ 9 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
    exact ⟨fun u v => (this.1 u v).trans h9, fun v => (this.2 v).trans h9⟩

/-- **Counter weights.** Every weight of `D(n+1)` is at most `9^n` (so the paper's
`≤ 9^{N'}` holds). -/
theorem counter_wb_succ (n : ℕ) : WB (counter (n + 1)) (9 ^ n) := by
  have := ext_wb (counter n) (counter_wb n) (by positivity)
  rw [RR_counter, sub_add_cancel, max_self] at this
  exact this

/-- `λ_j ≤ 9^n - 1` for the counter. -/
lemma counter_lamD_le (n : ℕ) (j : CV n) : lamD (counter n) j ≤ 9 ^ n - 1 :=
  (lamD_le_RR _ j).trans (RR_counter n).le

/-! ### The amplifier -/

namespace Amp

variable {B : Type*} [Fintype B] [DecidableEq B] (S : Field B) (N : ℕ)

/-- `G_i = W_i + Q + 1`. -/
def GG (i : ℕ) : ℤ := Wt S N i + QQ N + 1

lemma one_le_GG (i : ℕ) : 1 ≤ GG S N i := by
  unfold GG; linarith [Wt_nonneg S N i, QQ_pos N]

lemma mu_le_QQ (i : ℕ) : mu N i ≤ QQ N := by
  unfold mu QQ; exact pow_le_pow_right₀ (one_le_qq N) (by omega)

lemma rhoS_a_le (l : ℕ) : rhoS S N l .a ≤ GG S N l := by
  show max _ _ ≤ _; unfold GG
  exact max_le (by linarith [QQ_pos N]) (by linarith [Wt_nonneg S N l])

lemma rhoS_le (l : ℕ) (s : Sw) : rhoS S N l s ≤ 2 * GG S N l := by
  have hW := Wt_nonneg S N l; have hQ := QQ_pos N
  cases s
  · linarith [rhoS_a_le S N l, one_le_GG S N l]
  · show mu N l ≤ _; unfold GG; linarith [mu_le_QQ N l]
  · show max _ _ ≤ _; unfold GG; exact max_le (by linarith) (by linarith)

lemma rhoB_le_GG (i : ℕ) (j : B) : rhoB S N i j ≤ GG S N i := by
  have h1 : rhoB S N i j ≤ ∑ j, rhoB S N i j :=
    Finset.single_le_sum (fun j _ => (rhoB_pos S N i j).le) (mem_univ j)
  have h2 := Finset.sum_nonneg fun (l : Fin i) (_ : l ∈ univ) =>
    Finset.sum_nonneg fun s (_ : s ∈ univ) => (rhoS_pos S N l s).le
  have := Wt_eq S N i
  unfold GG; linarith [QQ_pos N]

lemma rhoB_succ (i : ℕ) (j : B) : rhoB S N (i + 1) j = 5 * rhoB S N i j := by
  unfold rhoB; rw [pow_succ]; ring

/-- `W_{i+1} ≤ 5 W_i + (ρ'_a + ρ'_c + ρ'_d)(i)`. -/
lemma Wt_succ_le (i : ℕ) : Wt S N (i + 1) ≤ 5 * Wt S N i + ∑ s, rhoS S N i s := by
  rw [Wt_eq, Wt_eq, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, rhoB_succ, ← Finset.mul_sum]
  have h2 := Finset.sum_nonneg fun (l : Fin i) (_ : l ∈ univ) =>
    Finset.sum_nonneg fun s (_ : s ∈ univ) => (rhoS_pos S N l s).le
  linarith

lemma GG_succ_le (i : ℕ) : GG S N (i + 1) ≤ 8 * GG S N i := by
  have h := Wt_succ_le S N i
  rw [sum_sw] at h
  have ha := rhoS_a_le S N i
  have hc : rhoS S N i .c ≤ QQ N := mu_le_QQ N i
  have hd : rhoS S N i .d ≤ 2 * Wt S N i + 1 + QQ N :=
    max_le (by linarith [QQ_pos N]) (by linarith [Wt_nonneg S N i])
  unfold GG at *; linarith [QQ_pos N]

lemma GG_le (i : ℕ) : GG S N i ≤ 8 ^ i * GG S N 0 := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ]; linarith [GG_succ_le S N i]

lemma tau_le {X : ℤ} (h : WB S X) (j : B) : tau S j ≤ (Fintype.card B + 1) * X := by
  unfold tau
  have : ∑ u, |S.J u j| ≤ ∑ _u : B, X := Finset.sum_le_sum fun u _ => h.1 u j
  simp at this; linarith [h.2 j]

lemma GG_zero_le {X : ℤ} (h : WB S X) :
    GG S N 0 ≤ Fintype.card B * ((Fintype.card B + 1) * X + QQ N) + QQ N + 1 := by
  unfold GG; rw [Wt_eq]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  have : ∑ j, rhoB S N 0 j ≤ ∑ _j : B, ((Fintype.card B + 1) * X + QQ N) :=
    Finset.sum_le_sum fun j _ => by unfold rhoB; simp; linarith [tau_le S h j]
  simp at this; linarith

/-- The amplifier bound: `X + 6(N+1)·8^N·(n((n+1)X + Q) + Q + 1)`, `n = |B|`, `Q = (2N+1)^N`. -/
def ampBound (N n : ℕ) (X : ℤ) : ℤ :=
  X + 6 * (N + 1) * 8 ^ N * (n * ((n + 1) * X + QQ N) + QQ N + 1)

lemma abs_coef_mul (s : Sw) {r : ℤ} (hr : 0 ≤ r) : |coef s * r| ≤ 2 * r := by
  rw [abs_mul, abs_of_nonneg hr]; cases s <;> simp [coef] <;> linarith

/-- All switch entries of level `i` are at most `6(N+1) G_i`. -/
lemma sw_entries (i : ℕ) :
    (∀ s s', |intra S N i s s'| ≤ 6 * (N + 1) * GG S N i) ∧
      ∀ s, |hS S N i s| ≤ 6 * (N + 1) * GG S N i := by
  have hG := one_le_GG S N i
  have hN : (0 : ℤ) ≤ N := by positivity
  have hW := Wt_nonneg S N i
  have hWG : Wt S N i + 1 ≤ GG S N i := by unfold GG; linarith [QQ_pos N]
  have hmu : mu N i ≤ GG S N i := by unfold GG; linarith [mu_le_QQ N i]
  have ha := rhoS_a_le S N i
  have hd := rhoS_le S N i .d
  have hapos := rhoS_pos S N i .a
  have hdpos := rhoS_pos S N i .d
  have hmupos := mu_pos N i
  have hJac0 : 0 ≤ Jac S N i := by unfold Jac; positivity
  have hJac : Jac S N i ≤ (2 * N + 1) * GG S N i := by
    unfold Jac; nlinarith
  have hJcd0 : 0 ≤ Jcd S N i := by
    unfold Jcd; have := le_max_left (2 * Wt S N i + 2 * N * rhoS S N i .d)
      (Jac S N i + Wt S N i + 2 * N * mu N i); nlinarith
  have hJcd : Jcd S N i ≤ (4 * N + 3) * GG S N i := by
    unfold Jcd
    have : max (2 * Wt S N i + 2 * N * rhoS S N i .d) (Jac S N i + Wt S N i + 2 * N * mu N i)
        ≤ (4 * N + 2) * GG S N i := max_le (by nlinarith) (by nlinarith)
    linarith
  constructor
  · intro s s'
    cases s <;> cases s' <;> simp only [intra, abs_zero, abs_of_nonneg hJac0,
      abs_of_nonneg hJcd0] <;> nlinarith
  · intro s
    cases s <;> simp only [hS]
    · rw [abs_of_nonneg (by linarith)]; nlinarith
    · have := abs_sub (Jcd S N i - Jac S N i - Wt S N i) (-mu N i)
      have := abs_sub (Jcd S N i - Jac S N i) (Wt S N i)
      have := abs_sub (Jcd S N i) (Jac S N i)
      rw [sub_neg_eq_add, abs_neg, abs_of_pos hmupos] at *
      rw [abs_of_nonneg hJcd0, abs_of_nonneg hJac0, abs_of_nonneg hW] at *
      nlinarith
    · have := abs_sub (2 * Wt S N i + 1) (Jcd S N i)
      rw [abs_of_nonneg hJcd0, abs_of_nonneg (by linarith : (0:ℤ) ≤ 2 * Wt S N i + 1)] at this
      nlinarith

theorem amp_wb {X : ℤ} (h : WB S X) (hX : 0 ≤ X) :
    WB (ampField S N) (ampBound N (Fintype.card B) X) := by
  have hG0 := GG_zero_le S N h
  have hK : ∀ i, i < N → 6 * (N + 1) * GG S N i ≤
      6 * (N + 1) * 8 ^ N * (Fintype.card B * ((Fintype.card B + 1) * X + QQ N) + QQ N + 1) := by
    intro i hi
    have h1 := GG_le S N i
    have h8 : (8:ℤ) ^ i ≤ 8 ^ N := pow_le_pow_right₀ (by norm_num) hi.le
    have hg0 : 0 ≤ GG S N 0 := by linarith [one_le_GG S N 0]
    have : GG S N i ≤ 8 ^ N * (Fintype.card B * ((Fintype.card B + 1) * X + QQ N) + QQ N + 1) :=
      h1.trans ((mul_le_mul_of_nonneg_right h8 hg0).trans
        (mul_le_mul_of_nonneg_left hG0 (by positivity)))
    have : (0:ℤ) ≤ 6 * (N + 1) := by positivity
    nlinarith
  have hpos : ∀ i, i < N → 0 ≤ 6 * (N + 1) * GG S N i := fun i _ => by
    have := one_le_GG S N i; positivity
  have hcross : ∀ i l : ℕ, l < N → ∀ s s', |coef s * rhoS S N l s'| ≤ 6 * (N + 1) * GG S N l :=
    fun i l _ s s' => by
      have := abs_coef_mul s (rhoS_pos S N l s').le
      have := rhoS_le S N l s'
      have := one_le_GG S N l
      have hN : (0 : ℤ) ≤ N := by positivity
      nlinarith
  have hK0 : 0 ≤
      6 * (N + 1) * 8 ^ N * (Fintype.card B * ((Fintype.card B + 1) * X + QQ N) + QQ N + 1) := by
    have := QQ_pos N; positivity
  have hbase : ∀ (i : Fin N) j s, |coef s * rhoB S N i j| ≤ 6 * (N + 1) * GG S N i := by
    intro i j s
    have := abs_coef_mul s (rhoB_pos S N i j).le
    have := rhoB_le_GG S N i j
    have := one_le_GG S N i
    have hN : (0 : ℤ) ≤ N := by positivity
    nlinarith
  unfold ampBound
  constructor
  · rintro (u | ⟨i, s⟩) (v | ⟨l, s'⟩)
    · exact (h.1 u v).trans (by linarith)
    · exact (hbase l u s').trans ((hK l l.isLt).trans (by linarith))
    · exact (hbase i v s).trans ((hK i i.isLt).trans (by linarith))
    · simp only [ampField]
      split_ifs with h1 h2
      · exact (hcross i l l.isLt s s').trans ((hK l l.isLt).trans (by linarith))
      · exact (hcross l i i.isLt s' s).trans ((hK i i.isLt).trans (by linarith))
      · exact ((sw_entries S N i).1 s s').trans ((hK i i.isLt).trans (by linarith))
  · rintro (u | ⟨i, s⟩)
    · exact (h.2 u).trans (by linarith)
    · exact ((sw_entries S N i).2 s).trans ((hK i i.isLt).trans (by linarith))

end Amp

/-! ### The lock and the ground vertex -/

namespace Lock

variable {VB VD : Type*} [Fintype VB] [DecidableEq VB] [Fintype VD] [DecidableEq VD]

lemma lock_wb (Bf : Field VB) (D : Field VD) (c : VB → ℤ) (κ : ℤ) {X : ℤ} (h : WB Bf X)
    (hX : 0 ≤ X) (hc : ∀ u, |c u| ≤ 1) :
    WB (lock Bf D c κ) (X + 2 * RR D + |κ| + 1) := by
  have hR : 0 ≤ RR D := Finset.sum_nonneg fun j _ => lamD_nonneg D j
  have hk := abs_nonneg κ
  have hl : ∀ j, |lamD D j| ≤ RR D := fun j => by
    rw [abs_of_nonneg (lamD_nonneg D j)]; exact lamD_le_RR D j
  constructor
  · rintro (u | _ | j) (u' | _ | j') <;> simp only [lock]
    · linarith [h.1 u u']
    · linarith [hc u]
    · simp; linarith
    · linarith [hc u']
    · simp; linarith
    · linarith [hl j']
    · simp; linarith
    · linarith [hl j]
    · linarith [abs_J_le_lamD D j j', lamD_le_RR D j']
  · rintro (u | _ | j) <;> simp only [lock]
    · linarith [h.2 u]
    · have := abs_add_le (∑ j, lamD D j) κ
      have : |∑ j, lamD D j| = RR D := abs_of_nonneg hR
      linarith
    · have h1 := abs_sub (D.h j) (lamD D j)
      have : |D.h j| ≤ lamD D j := by
        unfold lamD
        have := Finset.sum_nonneg fun u (_ : u ∈ univ) => abs_nonneg (D.J u j); linarith
      linarith [hl j, lamD_le_RR D j]

end Lock

lemma toCut_wb (S : Field V) {X : ℤ} (h : WB S X) (hX : 0 ≤ X) (Ω : ℤ) :
    WB (S.toCut Ω) (X + |Ω|) := by
  have := abs_nonneg Ω
  constructor
  · rintro (u | (_ | _)) (u' | (_ | _)) <;> simp only [Field.toCut]
    all_goals first
      | linarith [h.1 u u'] | linarith [h.2 u] | linarith [h.2 u'] | (simp; linarith)
  · intro v; simp [Field.toCut]; linarith

/-- The explicit choice `Ω* = ∑_v |h_v| + 1`. -/
def omegaStar (S : Field V) : ℤ := ∑ v, |S.h v| + 1

lemma lt_omegaStar (S : Field V) : ∑ v, |S.h v| < omegaStar S := by unfold omegaStar; omega

lemma omegaStar_le (S : Field V) {X : ℤ} (h : WB S X) :
    omegaStar S ≤ Fintype.card V * X + 1 := by
  unfold omegaStar
  have : ∑ v, |S.h v| ≤ ∑ _v : V, X := Finset.sum_le_sum fun v _ => h.2 v
  simp at this; linarith

lemma omegaStar_pos (S : Field V) : 0 < omegaStar S := by
  unfold omegaStar; have := Finset.sum_nonneg fun v (_ : v ∈ univ) => abs_nonneg (S.h v); omega

/-! ### The final instance -/

section Final

variable {VB : Type*} [Fintype VB] [DecidableEq VB]

lemma gauge_wb (B : Field VB) (q : Spin VB) {X : ℤ} (h : WB B X) : WB (B.gauge q) X := by
  have he : ∀ u, |eps q u| = 1 := fun u => by unfold eps; cases q u <;> simp [sgn]
  exact ⟨fun u v => by simp only [Field.gauge, abs_mul, he, one_mul]; exact h.1 u v,
    fun v => by simp only [Field.gauge, abs_mul, he, one_mul]; exact h.2 v⟩

lemma scale3_wb (B : Field VB) {X : ℤ} (h : WB B X) : WB (Lock.scale3 B) (3 * X) :=
  ⟨fun u v => by simp only [Lock.scale3, abs_mul]; norm_num; exact h.1 u v,
    fun v => by simp only [Lock.scale3, abs_mul]; norm_num; exact h.2 v⟩

/-- Vertex count of the final instance over a lock base `VB ⊕ Option (CV m)`. -/
lemma card_final (m : ℕ) :
    Fintype.card (Amp.AV (Lock.LV VB (CV m)) 10 ⊕ Bool) = Fintype.card VB + 4 * m + 33 := by
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
    card_CV, Fintype.card_bool]
  have : Fintype.card Amp.Sw = 3 := rfl
  omega

lemma card_lock (m : ℕ) : Fintype.card (Lock.LV VB (CV m)) = Fintype.card VB + 4 * m + 1 := by
  simp only [Fintype.card_sum, Fintype.card_option, card_CV]; omega

/-- The weight bound of the final instance in terms of the lock's bound `Y` and its size `n`:
`(n + 31)·ampBound 10 n Y + 1`. -/
def finalBound (n : ℕ) (Y : ℤ) : ℤ := (n + 31) * Amp.ampBound 10 n Y + 1

/-- Amplify, then add the ground vertex with `Ω* = ∑|h| + 1`. -/
lemma final_wb {W : Type*} [Fintype W] [DecidableEq W] (S : Field W) {Y : ℤ} (h : WB S Y)
    (hY : 0 ≤ Y) :
    WB (finalCut S (omegaStar (Amp.ampField S 10))) (finalBound (Fintype.card W) Y) := by
  have hA := Amp.amp_wb S 10 h hY
  have hA0 : 0 ≤ Amp.ampBound 10 (Fintype.card W) Y := by
    unfold Amp.ampBound; have := Amp.QQ_pos 10; positivity
  have hT := toCut_wb _ hA hA0 (omegaStar (Amp.ampField S 10))
  have hO := omegaStar_le _ hA
  have hc : Fintype.card (Amp.AV W 10) = Fintype.card W + 30 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have : Fintype.card Amp.Sw = 3 := rfl
    omega
  rw [hc] at hO
  push_cast at hO
  rw [abs_of_pos (omegaStar_pos _)] at hT
  unfold finalBound
  exact ⟨fun u v => (hT.1 u v).trans (by linarith), fun v => (hT.2 v).trans (by linarith)⟩

/-- `finalBound n Y ≤ 68·8^10·P^3·(Y + Q + 1)` once `n + 31 ≤ P`. -/
lemma finalBound_le (n : ℕ) {Y P : ℤ} (hY : 0 ≤ Y) (hP : (n : ℤ) + 31 ≤ P) :
    finalBound n Y ≤ 68 * 8 ^ 10 * P ^ 3 * (Y + Amp.QQ 10 + 1) := by
  unfold finalBound Amp.ampBound
  set Q := Amp.QQ 10
  have hQ : 0 < Q := Amp.QQ_pos 10
  set Z := Y + Q + 1 with hZ
  have hn : (0 : ℤ) ≤ n := by positivity
  have h1 : (n : ℤ) * ((n + 1) * Y + Q) + Q + 1 ≤ (n + 1) ^ 2 * Z := by
    rw [hZ]
    nlinarith [mul_nonneg hn hY, mul_nonneg hn hQ.le, mul_nonneg (mul_nonneg hn hn) hQ.le]
  have hZ1 : 1 ≤ Z := by linarith
  have hP1 : (n : ℤ) + 1 ≤ P := by linarith
  have hP0 : 0 ≤ (n : ℤ) + 1 := by linarith
  have h2 : (n + 1 : ℤ) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ hP0 hP1 2
  have hA : Y + 6 * ((10 : ℕ) + 1) * 8 ^ 10 * ((n : ℤ) * ((n + 1) * Y + Q) + Q + 1) ≤
      67 * 8 ^ 10 * P ^ 2 * Z := by
    have : (n + 1 : ℤ) ^ 2 * Z ≤ P ^ 2 * Z := mul_le_mul_of_nonneg_right h2 (by linarith)
    have : 1 ≤ P ^ 2 := by nlinarith
    push_cast; nlinarith
  have hP31 : 0 ≤ (n : ℤ) + 31 := by linarith
  have h3 := mul_le_mul hP hA (by
    have : 0 ≤ (n : ℤ) * ((n + 1) * Y + Q) + Q + 1 := by positivity
    push_cast; positivity) (by linarith)
  have hP3 : 1 ≤ P ^ 3 := one_le_pow₀ (by linarith)
  have : 1 ≤ P ^ 3 * Z := by nlinarith
  push_cast at h3 ⊢; nlinarith

lemma lt_two_pow (b : ℕ) : (5 * b + 192 : ℤ) ≤ 2 ^ (b + 8) := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    rw [pow_succ]; push_cast
    have : (1 : ℤ) ≤ 2 ^ (b + 8) := one_le_pow₀ (by norm_num)
    linarith

lemma nine_pow_le (m : ℕ) : (9 : ℤ) ^ m ≤ 2 ^ (4 * m) := by
  rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) m

/-- Common closing arithmetic: with `E = 9^{b+40}` and `Y + Q + 1 ≤ c·E·(1+X)`. -/
lemma close_arith (b : ℕ) {Y X : ℤ} (c : ℕ) (hY : 0 ≤ Y) (hX : 0 ≤ X)
    (hZ : Y + Amp.QQ 10 + 1 ≤ c * 9 ^ (b + 40) * (1 + X)) :
    finalBound (5 * b + 161) Y ≤ 68 * c * 2 ^ (7 * b + 214) * (1 + X) := by
  have h1 := finalBound_le (5 * b + 161) hY (P := 2 ^ (b + 8)) (by push_cast; linarith [lt_two_pow b])
  have h9 := nine_pow_le (b + 40)
  have hc : (0 : ℤ) ≤ c := by positivity
  have hE : 0 ≤ (9 : ℤ) ^ (b + 40) := by positivity
  have hZ' : Y + Amp.QQ 10 + 1 ≤ c * 2 ^ (4 * (b + 40)) * (1 + X) :=
    hZ.trans (by gcongr)
  have hP : (0 : ℤ) ≤ 68 * 8 ^ 10 * (2 ^ (b + 8)) ^ 3 := by positivity
  have := mul_le_mul_of_nonneg_left hZ' hP
  have he : (68 : ℤ) * 8 ^ 10 * (2 ^ (b + 8)) ^ 3 * (c * 2 ^ (4 * (b + 40)) * (1 + X)) =
      68 * c * 2 ^ (7 * b + 214) * (1 + X) := by
    rw [show (8 : ℤ) ^ 10 = 2 ^ 30 by norm_num, ← pow_mul]
    rw [show (68 : ℤ) * 2 ^ 30 * 2 ^ ((b + 8) * 3) * (c * 2 ^ (4 * (b + 40)) * (1 + X)) =
      68 * c * (2 ^ 30 * 2 ^ ((b + 8) * 3) * 2 ^ (4 * (b + 40))) * (1 + X) by ring,
      ← pow_add, ← pow_add]
    congr 3; ring
  linarith

lemma QQ10_le : Amp.QQ 10 + 1 ≤ 9 ^ 40 := by unfold Amp.QQ Amp.qq; norm_num

end Final

lemma WB.mono {W : Type*} [Fintype W] [DecidableEq W] {F : Field W} {X Y : ℤ} (h : WB F X)
    (hXY : X ≤ Y) : WB F Y := ⟨fun u v => (h.1 u v).trans hXY, fun v => (h.2 v).trans hXY⟩

/-! ### Theorem C and Theorem D with explicit sizes -/

section Sized

variable {VB V : Type*} [Fintype VB] [DecidableEq VB] [Fintype V] [DecidableEq V]

/-- The Theorem C base instance `lock(3·B^{q₀}, D(b+40, 1), v)`. -/
def instC (B : Field VB) (q₀ : Spin VB) (v : VB) : Field (Lock.LV VB (CV (Fintype.card VB + 40))) :=
  Lock.lockB (B.gauge q₀) (counter (Fintype.card VB + 40)) v

/-- The Theorem C output: amplify with `N = 10`, then the ground vertex with `Ω = Ω*`. -/
def finalC (B : Field VB) (q₀ : Spin VB) (v : VB) :=
  finalCut (instC B q₀ v) (omegaStar (Amp.ampField (instC B q₀ v) 10))

/-- The Theorem D base instance `lock(G_I, D(n₀+40, 1), κ = n₀ - 2k + 1)`. -/
def instD (G₀ : SimpleGraph V) [DecidableRel G₀.Adj] (k : ℕ) :
    Field (Lock.LV V (CV (Fintype.card V + 40))) :=
  Lock.lockD G₀ (counter (Fintype.card V + 40)) k

def finalD (G₀ : SimpleGraph V) [DecidableRel G₀.Adj] (k : ℕ) :=
  finalCut (instD G₀ k) (omegaStar (Amp.ampField (instD G₀ k) 10))

/-- **Vertex count**, Theorem C: `5b + 193`. -/
theorem card_finalC : Fintype.card (Amp.AV (Lock.LV VB (CV (Fintype.card VB + 40))) 10 ⊕ Bool) =
    5 * Fintype.card VB + 193 := by
  rw [card_final]; omega

/-- **Vertex count**, Theorem D: `5n₀ + 193`. -/
theorem card_finalD : Fintype.card (Amp.AV (Lock.LV V (CV (Fintype.card V + 40))) 10 ⊕ Bool) =
    5 * Fintype.card V + 193 := card_finalC

lemma instC_wb (B : Field VB) (q₀ : Spin VB) (v : VB) {X : ℤ} (hX : 0 ≤ X) (h : WB B X) :
    WB (instC B q₀ v) (3 * X + 2 * 9 ^ (Fintype.card VB + 40)) := by
  have := Lock.lock_wb (Lock.scale3 (B.gauge q₀)) (counter (Fintype.card VB + 40))
    (fun u => if u = v then 1 else 0) 0 (scale3_wb _ (gauge_wb B q₀ h)) (by linarith)
    (fun u => by split_ifs <;> simp)
  rw [RR_counter] at this
  exact this.mono (by simp)

/-- **Weights, Theorem C (exact form).** With `b = |V_B|` and `|J_B|, |h_B| ≤ X`, every weight
of the final instance is at most `finalBound (5b+161) (3X + 2·9^{b+40})`. -/
theorem finalC_wb_exact (B : Field VB) (q₀ : Spin VB) (v : VB) {X : ℤ} (hX : 0 ≤ X)
    (h : WB B X) :
    WB (finalC B q₀ v) (finalBound (5 * Fintype.card VB + 161)
      (3 * X + 2 * 9 ^ (Fintype.card VB + 40))) := by
  have := final_wb (instC B q₀ v) (instC_wb B q₀ v hX h) (by positivity)
  rwa [card_lock, show Fintype.card VB + 4 * (Fintype.card VB + 40) + 1 =
    5 * Fintype.card VB + 161 by omega] at this

/-- **Weights, Theorem C (closed form).** Every `|J|`, `|h|` (including `Ω*`) of the final
instance is at most `2^{7b+222}·(1 + X)`: `O(b + log X)` bits per weight. -/
theorem finalC_wb (B : Field VB) (q₀ : Spin VB) (v : VB) {X : ℤ} (hX : 0 ≤ X) (h : WB B X) :
    WB (finalC B q₀ v) (2 ^ (7 * Fintype.card VB + 222) * (1 + X)) := by
  refine (finalC_wb_exact B q₀ v hX h).mono ?_
  set b := Fintype.card VB
  have hE : (9 : ℤ) ^ 40 ≤ 9 ^ (b + 40) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hE0 : (0 : ℤ) ≤ 9 ^ (b + 40) := by positivity
  have := close_arith b (Y := 3 * X + 2 * 9 ^ (b + 40)) 3 (by positivity) hX (by
    have := QQ10_le; push_cast; nlinarith)
  have h2 : (68 : ℤ) * (3 : ℕ) * 2 ^ (7 * b + 214) * (1 + X) ≤ 2 ^ (7 * b + 222) * (1 + X) := by
    rw [show (2 : ℤ) ^ (7 * b + 222) = 2 ^ (7 * b + 214) * 256 by
      rw [← show (2 : ℤ) ^ 8 = 256 by norm_num, ← pow_add]]
    have : (0 : ℤ) ≤ 2 ^ (7 * b + 214) * (1 + X) := by positivity
    generalize (2 : ℤ) ^ (7 * b + 214) = T at this ⊢
    push_cast; nlinarith
  linarith

/-- The Ω of Theorem C is the explicit `Ω*`, and it is at most `(5b+191)·X_A + 1`. -/
theorem omegaC_spec (B : Field VB) (q₀ : Spin VB) (v : VB) :
    ∑ x, |(Amp.ampField (instC B q₀ v) 10).h x| < omegaStar (Amp.ampField (instC B q₀ v) 10) :=
  lt_omegaStar _

/-- **Theorem C, sized.** For `B` with weights `≤ X`, start `q₀` and target `v`, the explicit
instance `finalC B q₀ v` has `5b+193` vertices, all weights `≤ 2^{7b+222}(1+X)`, and the gap. -/
theorem theoremC_sized (B : Field VB) (hB : B.Wf) (q₀ : Spin VB) (v : VB) {X : ℤ} (hX : 0 ≤ X)
    (hBX : WB B X) :
    Fintype.card (Amp.AV (Lock.LV VB (CV (Fintype.card VB + 40))) 10 ⊕ Bool) =
        5 * Fintype.card VB + 193 ∧
      WB (finalC B q₀ v) (2 ^ (7 * Fintype.card VB + 222) * (1 + X)) ∧
      ((∃ ws, IsRun B.sys q₀ ws ∧ v ∈ ws) → 2 ^ (Fintype.card VB + 50) ≤ lam (finalC B q₀ v).sys) ∧
      ((∀ ws, IsRun B.sys q₀ ws → v ∉ ws) → lam (finalC B q₀ v).sys < 2 ^ (Fintype.card VB + 48)) :=
  ⟨card_finalC, finalC_wb B q₀ v hX hBX, theoremC_gauge B hB q₀ v (omegaC_spec B q₀ v)⟩

lemma isField_wb (G₀ : SimpleGraph V) [DecidableRel G₀.Adj] :
    WB (Lock.isField G₀) (3 * (Fintype.card V + 1)) := by
  have hn : (0 : ℤ) ≤ Fintype.card V := by positivity
  refine ⟨fun u u' => ?_, fun u => ?_⟩
  · simp only [Lock.isField]; split_ifs <;> simp; linarith
  · simp only [Lock.isField, abs_mul]
    have hd : ((univ.filter (G₀.Adj u)).card : ℤ) ≤ Fintype.card V := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    have hd0 : (0 : ℤ) ≤ (univ.filter (G₀.Adj u)).card := by positivity
    have := abs_sub (1 : ℤ) ((univ.filter (G₀.Adj u)).card)
    rw [abs_one, abs_of_nonneg hd0] at this
    norm_num; linarith

lemma instD_wb (G₀ : SimpleGraph V) [DecidableRel G₀.Adj] (k : ℕ) (hk : k ≤ Fintype.card V) :
    WB (instD G₀ k) (4 * Fintype.card V + 2 * 9 ^ (Fintype.card V + 40) + 3) := by
  have := Lock.lock_wb (Lock.isField G₀) (counter (Fintype.card V + 40)) (fun _ => 1)
    ((Fintype.card V : ℤ) - 2 * k + 1) (isField_wb G₀) (by positivity) (fun _ => by simp)
  rw [RR_counter] at this
  refine this.mono ?_
  have : |(Fintype.card V : ℤ) - 2 * k + 1| ≤ Fintype.card V + 1 := by
    rw [abs_le]; constructor <;> push_cast <;> omega
  linarith

/-- **Weights, Theorem D (exact form).** -/
theorem finalD_wb_exact (G₀ : SimpleGraph V) [DecidableRel G₀.Adj] (k : ℕ)
    (hk : k ≤ Fintype.card V) :
    WB (finalD G₀ k) (finalBound (5 * Fintype.card V + 161)
      (4 * Fintype.card V + 2 * 9 ^ (Fintype.card V + 40) + 3)) := by
  have := final_wb (instD G₀ k) (instD_wb G₀ k hk) (by positivity)
  rwa [card_lock, show Fintype.card V + 4 * (Fintype.card V + 40) + 1 =
    5 * Fintype.card V + 161 by omega] at this

/-- **Weights, Theorem D (closed form).** All weights are at most `2^{7n₀+223}`. -/
theorem finalD_wb (G₀ : SimpleGraph V) [DecidableRel G₀.Adj] (k : ℕ) (hk : k ≤ Fintype.card V) :
    WB (finalD G₀ k) (2 ^ (7 * Fintype.card V + 223)) := by
  refine (finalD_wb_exact G₀ k hk).mono ?_
  set n := Fintype.card V
  have hE : (9 : ℤ) ^ 40 * 9 ^ n = 9 ^ (n + 40) := by rw [← pow_add, add_comm]
  have hn9 : (n : ℤ) + 1 ≤ 9 ^ n := by
    have : n + 1 ≤ 9 ^ n := by
      induction n with
      | zero => simp
      | succ m ih => rw [pow_succ]; omega
    exact_mod_cast this
  have h40 : (9 : ℤ) ^ 40 ≥ 8 := by norm_num
  have h9 : (0 : ℤ) ≤ 9 ^ n := by positivity
  have := close_arith n (Y := 4 * n + 2 * 9 ^ (n + 40) + 3) 4 (X := 0) (by positivity) le_rfl (by
    have := QQ10_le; rw [← hE]; push_cast; nlinarith)
  have h2 : (68 : ℤ) * (4 : ℕ) * 2 ^ (7 * n + 214) * (1 + 0) ≤ 2 ^ (7 * n + 223) := by
    rw [show (2 : ℤ) ^ (7 * n + 223) = 2 ^ (7 * n + 214) * 512 by
      rw [← show (2 : ℤ) ^ 9 = 512 by norm_num, ← pow_add]]
    have : (0 : ℤ) ≤ 2 ^ (7 * n + 214) := by positivity
    generalize (2 : ℤ) ^ (7 * n + 214) = T at this ⊢
    push_cast; nlinarith
  linarith

theorem omegaD_spec (G₀ : SimpleGraph V) [DecidableRel G₀.Adj] (k : ℕ) :
    ∑ x, |(Amp.ampField (instD G₀ k) 10).h x| < omegaStar (Amp.ampField (instD G₀ k) 10) :=
  lt_omegaStar _

/-- **Theorem D, sized.** -/
theorem theoremD_sized (G₀ : SimpleGraph V) [DecidableRel G₀.Adj] (k : ℕ)
    (hk : k ≤ Fintype.card V) :
    Fintype.card (Amp.AV (Lock.LV V (CV (Fintype.card V + 40))) 10 ⊕ Bool) =
        5 * Fintype.card V + 193 ∧
      WB (finalD G₀ k) (2 ^ (7 * Fintype.card V + 223)) ∧
      ((∃ I, Lock.IsIndep G₀ I ∧ k ≤ I.card) → 2 ^ (Fintype.card V + 50) ≤ lam (finalD G₀ k).sys) ∧
      ((∀ I, Lock.IsIndep G₀ I → I.card < k) → lam (finalD G₀ k).sys < 2 ^ (Fintype.card V + 48)) :=
  ⟨card_finalD, finalD_wb G₀ k hk, theoremD_gap G₀ k hk (omegaD_spec G₀ k)⟩

end Sized

end FlipNCP.Hardness
