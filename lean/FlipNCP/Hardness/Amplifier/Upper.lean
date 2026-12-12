import FlipNCP.Hardness.Amplifier.Window

/-!
# Theorem A, upper bound, for the rule system (paper: `app:amplifier`)

`Λ_any(A(N;S)) ≤ 7^N(|S|+1) + 2^N(L_t(S) + |S|) + Λ_any(S)` (`lam_le`).

The proof follows the paper's count (`sec:amp:count`), but the temporal claims of
`sec:amp:after` are replaced
by state invariants and potentials, proved by induction along the run.

* **Corollary 7** (`switchFlips_add_one_le`): at most `7^N - 1` switch flips, from the window
  potential of Lemma 6 (`winPot_step`) and the recursion `K_i ≤ 6(1 + #flips above i)`.
* **The regime after the first all-off moment** (`Jreg`): all groups are proper (Lemma 3), and
  every level in `P_2` with `X_{>i} = 0` has `M_i = 0`. `Jreg` holds whenever all groups are
  off (`jreg_of_allOff`) and is preserved by every allowed flip (`jreg_flip`). This invariant
  packages Lemma F, Lemma S and Corollary 4: at every `U_3` performed in the regime the base is
  at `t` and the lower levels are in `P_0`.
* **Lemma 5.1** (`freeStart`): in the regime, a switch flip that makes all groups off is a
  `U_3` (`d` of a `P_2` group), and the base is then at `t`.
* **Lemma 5.2/5.3** (`u3Count_add_one_le`): at most `2^N - 1` `U_3`-flips are made in the
  regime, by the recursion `R_i ≤ 1 + #(U_3 above i)` (each return of `X_{>i}` to `0` in the
  regime is a `U_3` of a higher level, `xv_to_zero`).
* **Base flips** (`length_le_aux`): between two switch flips the base is either free (and runs
  as `S`) or pushed in a fixed direction (each base vertex flips at most once). A potential
  argument gives `len ≤ K(1+|S|) + |S| + Λ_any(S) + U·L_t(S)` with `K` switch flips and `U`
  regime `U_3`s: the free period starting at the first all-off moment costs `≤ Λ_any(S)`,
  every later free period starts at `t` (Lemma 5.1) after a `U_3` and costs `≤ L_t(S)`.

This gives `Λ_any(A) ≤ (7^N-1)(1+|S|) + |S| + Λ_any(S) + (2^N - 1)L_t(S)`, which is at most the
stated bound (the paper's `2^N|S|` term for base flips in non-free intervals is
absorbed by the `7^N|S|` term here).
-/

set_option linter.unusedSectionVars false

open Finset

namespace FlipNCP.Hardness.Amp

open Classical

variable {B : Type*} [Fintype B] [DecidableEq B] {N : ℕ} {R : FlipSys B}

/-! ### A recursion over levels -/

lemma level_recursion (H K : ℕ → ℕ) (c N : ℕ) (hN : H N = 0)
    (hstep : ∀ n < N, H n = K n + H (n + 1)) (hK : ∀ n < N, K n ≤ c * (1 + H (n + 1))) :
    ∀ n ≤ N, H n + 1 ≤ (c + 1) ^ (N - n) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = N - m := ⟨N - n, by omega⟩
  induction m with
  | zero => simp [hN]
  | succ m ih =>
    by_cases hm : m < N
    · have h1 := ih (by omega)
      have hlt : N - (m + 1) < N := by omega
      have e : N - (m + 1) + 1 = N - m := by omega
      rw [hstep _ hlt, e]
      have h2 := hK _ hlt
      rw [e] at h2
      have : N - (N - (m + 1)) = (N - (N - m)) + 1 := by omega
      rw [this, pow_succ]
      nlinarith
    · have : N - (m + 1) = N - m := by omega
      rw [this]; exact ih (by omega)

/-! ### Corollary 7 -/

/-- A switch of level `≥ n`. -/
def swAtLeast (n : ℕ) : AV B N → Bool
  | Sum.inl _ => false
  | Sum.inr (k, _) => decide (n ≤ k.val)

lemma lvl_count_le {σ : Spin (AV B N)} {vs : List (AV B N)} (h : IsRun (sys R N) σ vs)
    (i : Fin N) : (vs.filter (atLevel i)).length ≤ 6 * (1 + (vs.filter (aboveLevel i)).length) := by
  have := countW_le_of_potential (R := sys R N) (fun _ v => if atLevel i v then 1 else 0)
    (fun _ v => if aboveLevel i v then 6 else 0) (fun σ => winPot σ i)
    (fun σ v hv => winPot_step σ v hv i) h
  rw [countW_const, countW_const] at this
  have := winPot_le σ i
  nlinarith

/-- **Corollary 7.** A run makes at most `7^N - 1` switch flips. -/
theorem switchFlips_add_one_le {σ : Spin (AV B N)} {vs : List (AV B N)}
    (h : IsRun (sys R N) σ vs) : (vs.filter Sum.isRight).length + 1 ≤ 7 ^ N := by
  let H : ℕ → ℕ := fun n => (vs.filter (swAtLeast n)).length
  let K : ℕ → ℕ := fun n => (vs.filter (fun v => match v with
    | Sum.inl _ => false | Sum.inr (k, _) => decide (k.val = n))).length
  have key := level_recursion H K 6 N
    (by
      simp only [H]
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      rintro (j | ⟨k, s⟩) _
      · simp [swAtLeast]
      · simp [swAtLeast])
    (by
      intro n hn
      simp only [H, K]
      rw [← length_filter_or]
      · congr 1; apply List.filter_congr
        rintro (j | ⟨k, s⟩) _
        · simp [swAtLeast]
        · simp only [swAtLeast]
          by_cases h1 : n ≤ k.val <;> by_cases h2 : k.val = n <;> simp [h1, h2] <;> omega
      · rintro (j | ⟨k, s⟩)
        · simp
        · simp only [swAtLeast, decide_eq_true_eq]; omega)
    (by
      intro n hn
      have := lvl_count_le h ⟨n, hn⟩
      simp only [H, K]
      convert this using 3
      · funext v; rcases v with j | ⟨k, s⟩ <;> simp [atLevel, Fin.ext_iff]
      · congr 1)
    0 (Nat.zero_le _)
  simp only [H, Nat.sub_zero] at key
  convert key using 3
  apply List.filter_congr
  rintro (j | ⟨k, s⟩) _ <;> simp [swAtLeast]

/-! ### The regime after the first all-off moment -/

/-- The regime invariant. -/
def Jreg (σ : Spin (AV B N)) : Prop :=
  (∀ i, Proper σ i) ∧ ∀ i, IsP2 σ i → Xab σ i = 0 → LowClear σ i

lemma jreg_of_allOff {σ : Spin (AV B N)} (h : AllOff σ) : Jreg σ := by
  refine ⟨fun i => ?_, fun i hi _ => ?_⟩
  · have := (xf_eq_zero_iff _ _ _).mp (h i)
    unfold Proper; rw [this.1, this.2]; simp
  · have := h i; rw [xv_of_P2 hi] at this; norm_num at this

set_option synthInstance.maxSize 2000 in
/-- A group `(a,c,d)` that is proper, on, and turned off by an allowed flip with `X ≤ 0` was in
`P_2`, and the flip was its `d`. -/
lemma xf_to_zero (s : Sw) (a c d m : Bool) (h1 : c = true → a = true) (h2 : d = true → c = true)
    (hx : xf a c d ≠ 0) (hx' : xf (upd s a c d).1 (upd s a c d).2.1 (upd s a c d).2.2 = 0)
    (hmove : cur s a c d ≠ prefQ s a c d m) : s = .d ∧ a = true ∧ c = true ∧ d = false := by
  revert h1 h2 hx hx' hmove; revert a c d m; cases s <;> decide

lemma xv_flip_self (σ : Spin (AV B N)) (k : Fin N) (s : Sw) :
    xv (flip σ (sw k s)) k = xf (upd s (σ (sw k .a)) (σ (sw k .c)) (σ (sw k .d))).1
      (upd s (σ (sw k .a)) (σ (sw k .c)) (σ (sw k .d))).2.1
      (upd s (σ (sw k .a)) (σ (sw k .c)) (σ (sw k .d))).2.2 := by
  rw [upd_flip]; rfl

lemma move_prefQ {σ : Spin (AV B N)} {k : Fin N} {s : Sw} (hv : sys R N σ (sw k s))
    (hX : Xab σ k ≤ 0) :
    cur s (σ (sw k .a)) (σ (sw k .c)) (σ (sw k .d)) ≠
      prefQ s (σ (sw k .a)) (σ (sw k .c)) (σ (sw k .d)) (decide (LowClear σ k)) := by
  rw [sys_sw_iff] at hv
  rw [cur_eq]
  cases s <;> simp only [prefQ, pref] at hv ⊢ <;>
    revert hv <;> cases σ (sw k .a) <;> cases σ (sw k .c) <;> cases σ (sw k .d) <;>
    simp [hX]

/-- In the regime, a switch flip that turns off a group seen with `X_{>k} = 0` is a `U_3`. -/
lemma xv_to_zero {σ : Spin (AV B N)} (hJ : Jreg σ) {k : Fin N} {s : Sw}
    (hv : sys R N σ (sw k s)) (hXk : Xab σ k = 0) (hpos : xv σ k ≠ 0)
    (hzero : xv (flip σ (sw k s)) k = 0) : s = .d ∧ IsP2 σ k := by
  have := xf_to_zero s _ _ _ (decide (LowClear σ k)) (hJ.1 k).1 (hJ.1 k).2 hpos
    (by rw [← xv_flip_self]; exact hzero) (move_prefQ hv hXk.le)
  exact ⟨this.1, this.2⟩

/-- **The regime is invariant.** -/
lemma jreg_flip {σ : Spin (AV B N)} {v : AV B N} (hJ : Jreg σ) (hv : sys R N σ v) :
    Jreg (flip σ v) := by
  refine ⟨fun i => proper_flip hv (hJ.1 i), fun i hP2' hX' => ?_⟩
  rcases v with j | ⟨k, s⟩
  · -- a base move is impossible while a level in `P_2` sees `X = 0`
    exfalso
    have hP2 : IsP2 σ i := by simpa [IsP2] using hP2'
    have hX : Xab σ i = 0 := by simpa using hX'
    obtain ⟨hb, -⟩ := hJ.2 i hP2 hX
    have hpd := pushDown_of_proper hJ.1 (i := i) (by rw [xv_of_P2 hP2]; norm_num)
    have := (sys_bv_of_pushDown hpd j).mp hv
    rw [hb j] at this; exact absurd this (by simp)
  rcases lt_trichotomy k i with hk | rfl | hk
  · -- a lower move is impossible
    exfalso
    have hP2 : IsP2 σ i := by
      unfold IsP2 at hP2' ⊢; simpa [flip_sw_other_level σ (ne_of_gt hk)] using hP2'
    have hX : Xab σ i = 0 := by rwa [Xab_flip_sw_of_le σ hk.le] at hX'
    obtain ⟨-, hoff⟩ := hJ.2 i hP2 hX
    obtain ⟨-, hXk⟩ := lower_move_of_lowerOff hk hoff hv
    have := Xab_ge_of_between_proper σ hk (fun l _ _ => hJ.1 l)
    rw [xv_of_P2 hP2, hX] at this; omega
  · -- a move of level `i` into `P_2`: from `P_1` (a `Q`-fire); `P_3` is impossible with `X = 0`
    rw [LowClear_flip_sw_of_le σ le_rfl]
    rw [Xab_flip_sw_of_le σ le_rfl] at hX'
    have hp := hJ.1 k
    rw [sys_sw_iff] at hv
    obtain ⟨ha', hc', hd'⟩ := hP2'
    cases s
    · exfalso
      simp only [flip_sw_sw_of_ne σ (show (k, Sw.c) ≠ (k, Sw.a) by simp)] at hc'
      simp only [flip_self, Bool.not_eq_true'] at ha'
      exact absurd (hp.1 hc') (by simp [ha'])
    · simp only [flip_sw_sw_of_ne σ (show (k, Sw.a) ≠ (k, Sw.c) by simp)] at ha'
      simp only [flip_sw_sw_of_ne σ (show (k, Sw.d) ≠ (k, Sw.c) by simp)] at hd'
      simp only [flip_self, Bool.not_eq_true'] at hc'
      simp only [pref, hc', hd', ha', Bool.false_eq_true, false_iff, not_not,
        false_or, true_and] at hv
      exact hv.2
    · exfalso
      simp only [flip_sw_sw_of_ne σ (show (k, Sw.c) ≠ (k, Sw.d) by simp)] at hc'
      simp only [flip_self, Bool.not_eq_false'] at hd'
      simp only [pref, hd', hc', true_and, true_iff, not_le] at hv
      omega
  · -- a higher move
    have hP2 : IsP2 σ i := by
      unfold IsP2 at hP2' ⊢; simpa [flip_sw_other_level σ (ne_of_lt hk)] using hP2'
    rw [LowClear_flip_sw_of_le σ hk.le]
    by_cases hX : Xab σ i = 0
    · exact hJ.2 i hP2 hX
    · exfalso
      have hJ' : ∀ l, Proper (flip σ (sw k s)) l := fun l => proper_flip hv (hJ.1 l)
      -- after the move every level above `i` is off
      have hoff' : ∀ l, i < l → xv (flip σ (sw k s)) l = 0 := fun l hl =>
        xv_eq_zero_of_Xab_eq_zero hl (fun l _ => hJ' l) hX'
      have hsame : ∀ l, l ≠ k → xv (flip σ (sw k s)) l = xv σ l := fun l hl =>
        xv_flip_sw_of_ne σ hl s
      have hXk : Xab σ k = 0 := by
        rw [← Xab_flip_sw_of_le σ le_rfl s]
        unfold Xab
        exact Finset.sum_eq_zero fun l _ => by
          split_ifs with hl; exacts [hoff' l (hk.trans hl), rfl]
      have hpos : xv σ k ≠ 0 := by
        intro h0
        apply hX
        unfold Xab
        refine Finset.sum_eq_zero fun l _ => ?_
        split_ifs with hl
        · by_cases hlk : l = k
          · subst hlk; exact h0
          · rw [← hsame l hlk]; exact hoff' l hl
        · rfl
      obtain ⟨-, hP2k⟩ := xv_to_zero hJ hv hXk hpos (hoff' k hk)
      obtain ⟨-, hoffk⟩ := hJ.2 k hP2k hXk
      have := hoffk i hk .a
      rw [hP2.1] at this; exact absurd this (by simp)

lemma jreg_final {σ : Spin (AV B N)} {vs : List (AV B N)} (hr : IsRun (sys R N) σ vs)
    (h : Jreg σ) : Jreg (final σ vs) := by
  induction vs generalizing σ with
  | nil => exact h
  | cons v vs ih => exact ih hr.2 (jreg_flip h hr.1)

/-- **Lemma 5.1.** In the regime, a switch flip that makes every group off is a `U_3`, and the
base is then at `t`. -/
lemma freeStart {σ : Spin (AV B N)} (hJ : Jreg σ) {k : Fin N} {s : Sw}
    (hv : sys R N σ (sw k s)) (hoff : AllOff (flip σ (sw k s))) :
    s = .d ∧ IsP2 σ k ∧ BaseAtT σ := by
  have hsame : ∀ l, l ≠ k → xv σ l = 0 := fun l hl => by
    rw [← xv_flip_sw_of_ne σ hl s]; exact hoff l
  have hXk : Xab σ k = 0 := Finset.sum_eq_zero fun l _ => by
    split_ifs with hl; exacts [hsame l (ne_of_gt hl), rfl]
  have hpos : xv σ k ≠ 0 := by
    intro h0
    have h1 := hoff k
    rw [xv_flip_self] at h1
    have h2 : xf (σ (sw k .a)) (σ (sw k .c)) (σ (sw k .d)) = 0 := h0
    revert h1 h2; cases s <;>
      cases σ (sw k .a) <;> cases σ (sw k .c) <;> cases σ (sw k .d) <;> decide
  obtain ⟨hs, hP2⟩ := xv_to_zero hJ hv hXk hpos (hoff k)
  exact ⟨hs, hP2, (hJ.2 k hP2 hXk).1⟩

/-! ### Counting `U_3`s in the regime (Lemma 5.2, 5.3) -/

/-- A `U_3`-flip: `d` of a group in `P_2`, made in the regime. -/
def IsU3J (σ : Spin (AV B N)) : AV B N → Prop
  | Sum.inl _ => False
  | Sum.inr (k, s) => Jreg σ ∧ s = .d ∧ IsP2 σ k

/-- `IsU3J` at a level satisfying `p`. -/
def IsU3At (p : Fin N → Prop) (σ : Spin (AV B N)) : AV B N → Prop
  | Sum.inl _ => False
  | Sum.inr (k, s) => p k ∧ Jreg σ ∧ s = .d ∧ IsP2 σ k

/-- `IsP3`. -/
def IsP3 (σ : Spin (AV B N)) (i : Fin N) : Prop :=
  σ (sw i .a) = true ∧ σ (sw i .c) = true ∧ σ (sw i .d) = true

open Classical in
/-- The per-level potential: `1` if level `i` can still perform a `U_3` before `X_{>i}` leaves
`0` (and `1` outside the regime). -/
noncomputable def u3Pot (σ : Spin (AV B N)) (i : Fin N) : ℕ :=
  if Jreg σ then (if Xab σ i = 0 ∧ ¬ IsP3 σ i then 1 else 0) else 1

lemma u3Pot_le (σ : Spin (AV B N)) (i : Fin N) : u3Pot σ i ≤ 1 := by
  unfold u3Pot; split_ifs <;> simp

/-- A flip of a `P_3` group in the regime is `D_3` and needs `X > 0`. -/
lemma leave_P3 {σ : Spin (AV B N)} {k : Fin N} {s : Sw} (hv : sys R N σ (sw k s))
    (h3 : IsP3 σ k) : s = .d ∧ 0 < Xab σ k := by
  rw [sys_sw_iff] at hv
  obtain ⟨ha, hc, hd⟩ := h3
  cases s <;> simp [pref, ha, hc, hd] at hv
  exact ⟨rfl, hv⟩

lemma u3Pot_step (σ : Spin (AV B N)) (v : AV B N) (hv : sys R N σ v) (i : Fin N) :
    u3Pot (flip σ v) i + (if IsU3At (· = i) σ v then 1 else 0) ≤
      u3Pot σ i + (if IsU3At (i < ·) σ v then 1 else 0) := by
  classical
  by_cases hJ : Jreg σ
  swap
  · have : ¬ IsU3At (· = i) σ v := by
      rcases v with j | ⟨k, s⟩
      · exact id
      · exact fun h => hJ h.2.1
    simp only [this, ite_false, add_zero]
    have := u3Pot_le (flip σ v) i
    unfold u3Pot at *; simp only [hJ, ite_false] at *; omega
  have hJ' := jreg_flip hJ hv
  rcases v with j | ⟨k, s⟩
  · simp [IsU3At, u3Pot, hJ, hJ', IsP3]
  rcases lt_trichotomy k i with hk | rfl | hk
  · -- lower moves do not touch `X_{>i}` or group `i`
    have h1 : ¬ IsU3At (· = i) σ (sw k s) := fun h => (ne_of_lt hk) h.1
    have h2 : ¬ IsU3At (i < ·) σ (sw k s) := fun h => (not_lt.mpr hk.le) h.1
    simp only [h1, h2, ite_false, add_zero]
    unfold u3Pot
    simp only [hJ, hJ', ite_true, Xab_flip_sw_of_le σ hk.le, IsP3,
      flip_sw_other_level σ (ne_of_gt hk)]
    split_ifs <;> simp_all
  · -- moves of level `i`
    have h2 : ¬ IsU3At (k < ·) σ (sw k s) := fun h => lt_irrefl _ h.1
    simp only [h2, ite_false, add_zero]
    unfold u3Pot
    simp only [hJ, hJ', ite_true, Xab_flip_sw_of_le σ le_rfl]
    by_cases hU : IsU3At (· = k) σ (sw k s)
    · have hU' := hU
      obtain ⟨-, -, rfl, hP2⟩ := hU'
      simp only [hU, ite_true]
      have : IsP3 (flip σ (sw k .d)) k := by
        refine ⟨?_, ?_, ?_⟩
        · rw [flip_sw_sw_of_ne σ (by simp)]; exact hP2.1
        · rw [flip_sw_sw_of_ne σ (by simp)]; exact hP2.2.1
        · simp [hP2.2.2]
      have hn3 : ¬ IsP3 σ k := fun h => by have := h.2.2; rw [hP2.2.2] at this; simp at this
      have hX : Xab σ k ≤ 0 := by
        rw [sys_sw_iff] at hv; simp [pref, hP2.2.2, hP2.2.1] at hv; exact hv
      have hX0 : Xab σ k = 0 := le_antisymm hX (Xab_nonneg fun l _ => hJ.1 l)
      simp [this, hn3, hX0]
    · simp only [hU, ite_false, add_zero]
      -- otherwise `P_3`-status changes only by `D_3`, which needs `X > 0`
      by_cases h3 : IsP3 σ k
      · obtain ⟨rfl, hX⟩ := leave_P3 hv h3
        simp [show Xab σ k ≠ 0 from ne_of_gt hX]
      · by_cases h3' : IsP3 (flip σ (sw k s)) k
        · exfalso; apply hU
          refine ⟨rfl, hJ, ?_⟩
          obtain ⟨ha, hc, hd⟩ := h3'
          have hp := hJ.1 k
          cases s
          · simp at ha; simp [flip_sw_sw_of_ne σ (show (k, Sw.c) ≠ (k, Sw.a) by simp)] at hc
            exact absurd (hp.1 hc) (by simp [ha])
          · simp at hc; simp [flip_sw_sw_of_ne σ (show (k, Sw.d) ≠ (k, Sw.c) by simp)] at hd
            exact absurd (hp.2 hd) (by simp [hc])
          · simp at hd
            refine ⟨rfl, ?_, ?_, hd⟩
            · simpa [flip_sw_sw_of_ne σ (show (k, Sw.a) ≠ (k, Sw.d) by simp)] using ha
            · simpa [flip_sw_sw_of_ne σ (show (k, Sw.c) ≠ (k, Sw.d) by simp)] using hc
        · simp [h3, h3']
  · -- higher moves: `X_{>i}` returns to `0` only by a `U_3` above `i`
    have h1 : ¬ IsU3At (· = i) σ (sw k s) := fun h => (ne_of_gt hk) h.1
    simp only [h1, ite_false, add_zero]
    have hgrp : IsP3 (flip σ (sw k s)) i ↔ IsP3 σ i := by
      simp [IsP3, flip_sw_other_level σ (ne_of_lt hk)]
    unfold u3Pot
    simp only [hJ, hJ', ite_true, hgrp]
    by_cases hU : IsU3At (i < ·) σ (sw k s)
    · simp only [hU, ite_true]; split_ifs <;> omega
    · simp only [hU, ite_false, add_zero]
      by_cases hX' : Xab (flip σ (sw k s)) i = 0
      · -- then `X_{>i}` was already `0`
        have hX : Xab σ i = 0 := by
          by_contra hX
          apply hU
          have hJ'p : ∀ l, Proper (flip σ (sw k s)) l := hJ'.1
          have hoff' : ∀ l, i < l → xv (flip σ (sw k s)) l = 0 := fun l hl =>
            xv_eq_zero_of_Xab_eq_zero hl (fun l _ => hJ'p l) hX'
          have hsame : ∀ l, l ≠ k → xv (flip σ (sw k s)) l = xv σ l := fun l hl =>
            xv_flip_sw_of_ne σ hl s
          have hXk : Xab σ k = 0 := by
            rw [← Xab_flip_sw_of_le σ le_rfl s]
            exact Finset.sum_eq_zero fun l _ => by
              split_ifs with hl; exacts [hoff' l (hk.trans hl), rfl]
          have hpos : xv σ k ≠ 0 := by
            intro h0; apply hX
            refine Finset.sum_eq_zero fun l _ => ?_
            split_ifs with hl
            · by_cases hlk : l = k
              · subst hlk; exact h0
              · rw [← hsame l hlk]; exact hoff' l hl
            · rfl
          obtain ⟨rfl, hP2k⟩ := xv_to_zero hJ hv hXk hpos (hoff' k hk)
          exact ⟨hk, hJ, rfl, hP2k⟩
        simp [hX', hX]
      · simp only [hX', false_and, ite_false]; exact Nat.zero_le _

/-- `U_3`s made in the regime. -/
noncomputable def u3Count (σ : Spin (AV B N)) (vs : List (AV B N)) : ℕ :=
  countW (fun σ v => if IsU3J σ v then 1 else 0) σ vs

/-- `U_3`s in the regime at levels satisfying `p`. -/
noncomputable def cntU (p : Fin N → Prop) (σ : Spin (AV B N)) (vs : List (AV B N)) : ℕ :=
  countW (fun σ v => if IsU3At p σ v then 1 else 0) σ vs

lemma cntU_or (p q : Fin N → Prop) (hpq : ∀ k, ¬ (p k ∧ q k)) (σ : Spin (AV B N))
    (vs : List (AV B N)) : cntU (fun k => p k ∨ q k) σ vs = cntU p σ vs + cntU q σ vs := by
  induction vs generalizing σ with
  | nil => rfl
  | cons v vs ih =>
    simp only [cntU, countW_cons] at ih ⊢
    rw [ih]
    rcases v with j | ⟨k, s⟩
    · simp [IsU3At]
    · have := hpq k
      by_cases hp : p k <;> by_cases hq : q k <;> simp_all [IsU3At] <;> split_ifs <;> omega

lemma cntU_congr (p q : Fin N → Prop) (hpq : ∀ k, p k ↔ q k) (σ : Spin (AV B N))
    (vs : List (AV B N)) : cntU p σ vs = cntU q σ vs := by
  have : p = q := funext fun k => propext (hpq k)
  rw [this]

lemma cntU_false (σ : Spin (AV B N)) (vs : List (AV B N)) :
    cntU (fun k : Fin N => N ≤ k.val) σ vs = 0 := by
  induction vs generalizing σ with
  | nil => rfl
  | cons v vs ih =>
    simp only [cntU, countW_cons] at ih ⊢
    rw [ih]
    rcases v with j | ⟨k, s⟩
    · simp [IsU3At]
    · simp [IsU3At, not_le.mpr k.isLt]

/-- **Lemma 5.2–5.3.** At most `2^N - 1` `U_3`s are made in the regime. -/
theorem u3Count_add_one_le {σ : Spin (AV B N)} {vs : List (AV B N)}
    (h : IsRun (sys R N) σ vs) : u3Count σ vs + 1 ≤ 2 ^ N := by
  let H : ℕ → ℕ := fun n => cntU (fun k => n ≤ k.val) σ vs
  let K : ℕ → ℕ := fun n => cntU (fun k => k.val = n) σ vs
  have key := level_recursion H K 1 N (cntU_false σ vs)
    (by
      intro n hn
      simp only [H, K]
      rw [← cntU_or _ _ (fun k h => by omega)]
      exact cntU_congr _ _ (fun k => by omega) σ vs)
    (by
      intro n hn
      have := countW_le_of_potential (R := sys R N)
        (fun σ v => if IsU3At (· = (⟨n, hn⟩ : Fin N)) σ v then 1 else 0)
        (fun σ v => if IsU3At ((⟨n, hn⟩ : Fin N) < ·) σ v then 1 else 0)
        (fun σ => u3Pot σ ⟨n, hn⟩) (fun σ v hv => u3Pot_step σ v hv ⟨n, hn⟩) h
      have hle := u3Pot_le σ ⟨n, hn⟩
      simp only [H, K, one_mul]
      rw [cntU_congr (fun k : Fin N => k.val = n) (· = (⟨n, hn⟩ : Fin N))
        (fun k => by simp [Fin.ext_iff]),
        cntU_congr (fun k : Fin N => n + 1 ≤ k.val) ((⟨n, hn⟩ : Fin N) < ·)
        (fun k => by simp only [Fin.lt_def]; omega)]
      simp only [cntU]; omega)
    0 (Nat.zero_le _)
  simp only [H, Nat.sub_zero] at key
  have : u3Count σ vs = cntU (fun k : Fin N => 0 ≤ k.val) σ vs := by
    simp only [u3Count, cntU]
    congr 1; funext σ v
    rcases v with j | ⟨k, s⟩ <;> simp [IsU3J, IsU3At] <;> (try congr)
  rw [this]; exact key

end FlipNCP.Hardness.Amp
