import FlipNCP.Hardness.Amplifier.Rules

/-!
# Lemma 6 and Corollary 7: switch flips in general (paper: `cl:window`, `cl:switch-total`)

**Lemma 6.** In a *window* of level `i` (a stretch of the run in which no switch of a higher
level flips), the switches of level `i` flip at most `6` times.
**Corollary 7.** In every run the switches flip at most `7^N - 1` times in total.

Instead of the paper's case analysis over the times inside a window, Lemma 6 is proved
with a *window potential* `winPot σ i ≤ 6` (`winPot_step`): it never increases under flips of
lower levels or of the base, drops by at least `1` at every flip of level `i`, and is at most
`6` after a flip of a higher level. Inside a window `X = X_{>i}` is constant, and:

* if `X > 0`, the potential is the longest-path table `T2` of the automaton
  "`a` follows `c`, `c` follows `d`, `d` falls";
* if `X ≤ 0`, it is the table `TQ` of the automaton with the adversarial input `M_i = 0`,
  refined by two predicates of the state that encode a claim inside the paper's case analysis:
  `Good` (level `i` is in `P_2` after a `Q`-fire: the lower groups are proper, a lower switch is
  on only if `X ≤ -4`, the base has left `t` only if the top non-zero level above `i` has
  `x < 0`), and `Stuck` (level `i` is in `P_1` and `M_i > 0` for the rest of the window).
  `Good` and `Stuck` are preserved by lower and base flips (`good_env`, `stuck_env`), a `Q`-fire
  creates `Good` (`good_qfire`), and dropping `c` from a `Good` state creates `Stuck`
  (`stuck_drop`). The tables were computed by exhaustive search over the abstract automaton
  (max `6` for `X > 0`, `4` for `X ≤ 0`), and their properties are checked by `decide`.

Corollary 7 then follows from the weighted potential lemma
(`K_i ≤ 6(1 + #flips above i)`) by downward induction on the level.
-/

set_option linter.unusedSectionVars false

open Finset

namespace FlipNCP.Hardness.Amp

variable {B : Type*} [Fintype B] [DecidableEq B] {N : ℕ} {R : FlipSys B}

/-! ### The tables -/

/-- Longest number of level-`i` flips in a window with `X > 0`. -/
def T2 : Bool → Bool → Bool → ℕ
  | false, false, false => 0
  | false, false, true => 5
  | false, true, false => 3
  | false, true, true => 4
  | true, false, false => 1
  | true, false, true => 6
  | true, true, false => 2
  | true, true, true => 3

/-- Longest number of level-`i` flips in a window with `X ≤ 0`, given `Good` (`g`) and
`Stuck` (`s`). -/
def TQ : Bool → Bool → Bool → Bool → Bool → ℕ
  | false, false, false, _, _ => 3
  | false, false, true, _, _ => 4
  | false, true, false, _, _ => 4
  | false, true, true, _, _ => 1
  | true, false, false, _, s => if s then 0 else 2
  | true, false, true, _, _ => 3
  | true, true, false, g, _ => if g then 1 else 3
  | true, true, true, _, _ => 0

lemma T2_le (a c d : Bool) : T2 a c d ≤ 6 := by revert a c d; decide
lemma TQ_le (a c d g s : Bool) : TQ a c d g s ≤ 6 := by revert a c d g s; decide

/-- `TQ` decreases when `Good` or `Stuck` becomes true. -/
lemma TQ_mono (a c d g s g' s' : Bool) (hg : g = true → g' = true) (hs : s = true → s' = true) :
    TQ a c d g' s' ≤ TQ a c d g s := by
  revert a c d g s g' s'; decide

/-- The new value of the flipped switch. -/
def upd (s : Sw) (a c d : Bool) : Bool × Bool × Bool :=
  match s with
  | .a => (!a, c, d)
  | .c => (a, !c, d)
  | .d => (a, c, !d)

/-- Preferences with `X > 0`. -/
def pref2 (s : Sw) (a c d : Bool) : Bool :=
  match s with
  | .a => c
  | .c => d
  | .d => false

/-- Preferences with `X ≤ 0` and `m = [M_i = 0]`. -/
def prefQ (s : Sw) (a c d m : Bool) : Bool :=
  match s with
  | .a => true
  | .c => d || (a && m)
  | .d => c

/-- The current value of a switch. -/
def cur (s : Sw) (a c d : Bool) : Bool :=
  match s with
  | .a => a
  | .c => c
  | .d => d

lemma T2_step (s : Sw) (a c d : Bool) (hmove : cur s a c d ≠ pref2 s a c d) :
    T2 (upd s a c d).1 (upd s a c d).2.1 (upd s a c d).2.2 + 1 ≤ T2 a c d := by
  revert hmove; revert a c d; cases s <;> decide

set_option synthInstance.maxSize 2000 in
lemma TQ_step (s : Sw) (a c d m g s' g' t' : Bool)
    (hg : g = true → a = true ∧ c = true ∧ d = false)
    (hs : s' = true → a = true ∧ c = false ∧ d = false ∧ m = false)
    (hmove : cur s a c d ≠ prefQ s a c d m)
    (hg' : g' = true → (upd s a c d) = (true, true, false))
    (ht' : t' = true → (upd s a c d) = (true, false, false))
    (hq : s = .c → c = false → d = false → a = true → m = true → g' = true)
    (hdrop : s = .c → c = true → g = true → t' = true) :
    TQ (upd s a c d).1 (upd s a c d).2.1 (upd s a c d).2.2 g' t' + 1 ≤ TQ a c d g s' := by
  revert hg hs hmove hg' ht' hq hdrop; revert a c d m g s' g' t'; cases s <;> decide

/-! ### `Good` and `Stuck` -/

section GoodStuck
variable (σ : Spin (AV B N)) (i : Fin N)

/-- The top non-zero level above `i` exists and has `x < 0`. -/
def Neg : Prop := ∃ k, i < k ∧ xv σ k < 0 ∧ ∀ l, k < l → xv σ l = 0

/-- Level `i` is in `P_2` after a `Q`-fire (the state part of that claim). -/
def Good : Prop :=
  IsP2 σ i ∧ (∀ l < i, Proper σ l) ∧ (¬ LowerOff σ i → Xab σ i ≤ -4) ∧ (¬ BaseAtT σ → Neg σ i)

/-- Level `i` is in `P_1` with `M_i > 0` for the rest of the window. -/
def Stuck : Prop :=
  IsP1 σ i ∧ ((¬ BaseAtT σ ∧ Neg σ i) ∨
    ((∀ l < i, Proper σ l) ∧ ¬ LowerOff σ i ∧ Xab σ i ≤ -4))

end GoodStuck

/-- A move of the base or of a level below `i`. -/
def IsEnv (i : Fin N) : AV B N → Prop
  | Sum.inl _ => True
  | Sum.inr (l, _) => l < i

lemma Neg_flip_env {σ : Spin (AV B N)} {i : Fin N} {v : AV B N} (hv : IsEnv i v) :
    Neg (flip σ v) i ↔ Neg σ i := by
  rcases v with j | ⟨l, s⟩
  · simp [Neg]
  · simp only [IsEnv] at hv
    have h : ∀ k, i < k → xv (flip σ (sw l s)) k = xv σ k := fun k hk =>
      xv_flip_sw_of_ne σ (by intro e; subst e; exact absurd (hv.trans hk) (lt_irrefl _)) s
    unfold Neg
    constructor
    · rintro ⟨k, hk, hneg, ha⟩
      exact ⟨k, hk, (h k hk) ▸ hneg, fun l' hl' => (h l' (hk.trans hl')) ▸ ha l' hl'⟩
    · rintro ⟨k, hk, hneg, ha⟩
      exact ⟨k, hk, (h k hk).symm ▸ hneg, fun l' hl' => (h l' (hk.trans hl')).symm ▸ ha l' hl'⟩

lemma group_flip_env {σ : Spin (AV B N)} {i : Fin N} {v : AV B N} (hv : IsEnv i v) (s : Sw) :
    flip σ v (sw i s) = σ (sw i s) := by
  rcases v with j | ⟨l, s'⟩
  · simp
  · simp only [IsEnv] at hv; exact flip_sw_other_level σ (ne_of_gt hv) s' s

lemma Xab_flip_env {σ : Spin (AV B N)} {i : Fin N} {v : AV B N} (hv : IsEnv i v) :
    Xab (flip σ v) i = Xab σ i := by
  rcases v with j | ⟨l, s'⟩
  · simp
  · simp only [IsEnv] at hv; exact Xab_flip_sw_of_le σ hv.le s'

lemma IsP2_flip_env {σ : Spin (AV B N)} {i : Fin N} {v : AV B N} (hv : IsEnv i v) :
    IsP2 (flip σ v) i ↔ IsP2 σ i := by simp [IsP2, group_flip_env hv]

lemma IsP1_flip_env {σ : Spin (AV B N)} {i : Fin N} {v : AV B N} (hv : IsEnv i v) :
    IsP1 (flip σ v) i ↔ IsP1 σ i := by simp [IsP1, group_flip_env hv]

/-- If all switches below `i` are off, the groups strictly between `l < i` and `i` are off. -/
lemma xv_between_of_lowerOff {σ : Spin (AV B N)} {i : Fin N} (h : LowerOff σ i) :
    ∀ k, k < i → xv σ k = 0 := fun k hk => xv_eq_zero_of_off fun s => h k hk s

/-- A lower switch that may flip while all lower switches are off is `a_l` with
`X_{>l} ≤ 0`. -/
lemma lower_move_of_lowerOff {σ : Spin (AV B N)} {i l : Fin N} {s : Sw} (hl : l < i)
    (hoff : LowerOff σ i) (hv : sys R N σ (sw l s)) : s = .a ∧ Xab σ l ≤ 0 := by
  rw [sys_sw_iff] at hv
  have h0 := hoff l hl
  cases s
  · simp only [pref, h0 .a, h0 .c] at hv; exact ⟨rfl, by simpa using hv⟩
  · simp [pref, h0] at hv
  · simp [pref, h0] at hv

/-- `PushUp` while level `i` is on forces `Neg`. -/
lemma neg_of_pushUp {σ : Spin (AV B N)} {i : Fin N} (hi : 0 < xv σ i) (h : PushUp σ) :
    Neg σ i := by
  obtain ⟨k, hk, ha⟩ := h
  refine ⟨k, ?_, hk, ha⟩
  rcases lt_trichotomy i k with h1 | rfl | h1
  · exact h1
  · omega
  · have := ha i h1; omega

/-- `Neg` while level `i` is on gives `PushUp`. -/
lemma pushUp_of_neg {σ : Spin (AV B N)} {i : Fin N} (h : Neg σ i) : PushUp σ := by
  obtain ⟨k, -, hk, ha⟩ := h; exact ⟨k, hk, ha⟩

lemma good_env {σ : Spin (AV B N)} {i : Fin N} {v : AV B N} (hX : Xab σ i ≤ 0)
    (hv : sys R N σ v) (he : IsEnv i v) (hG : Good σ i) : Good (flip σ v) i := by
  obtain ⟨hP2, hprop, hlow, hbase⟩ := hG
  refine ⟨(IsP2_flip_env he).mpr hP2, fun l hl => proper_flip hv (hprop l hl), ?_, ?_⟩
  · rw [Xab_flip_env he]
    intro hnot
    by_cases hoff : LowerOff σ i
    · rcases v with j | ⟨l, s⟩
      · exact absurd ((LowerOff_flip_bv σ j i).mpr hoff) hnot
      · simp only [IsEnv] at he
        obtain ⟨-, hXl⟩ := lower_move_of_lowerOff he hoff hv
        rw [Xab_of_between_off σ he (fun k _ hk => xv_between_of_lowerOff hoff k hk),
          xv_of_P2 hP2] at hXl
        omega
    · exact hlow hoff
  · rw [Neg_flip_env he]
    intro hnb
    by_cases hb : BaseAtT σ
    · rcases v with j | ⟨l, s⟩
      · have h4 : 0 < xv σ i := by rw [xv_of_P2 hP2]; norm_num
        rcases allOff_or_push σ with h | h | h
        · have := h i; omega
        · have := (sys_bv_of_pushDown h j).mp hv; rw [hb j] at this; exact absurd this (by simp)
        · exact neg_of_pushUp h4 h
      · exact absurd ((BaseAtT_flip_sw σ l s).mpr hb) hnb
    · exact hbase hb

lemma stuck_env {σ : Spin (AV B N)} {i : Fin N} {v : AV B N}
    (hv : sys R N σ v) (he : IsEnv i v) (hS : Stuck σ i) : Stuck (flip σ v) i := by
  obtain ⟨hP1, hA | ⟨hprop, hnoff, hX⟩⟩ := hS
  · refine ⟨(IsP1_flip_env he).mpr hP1, Or.inl ⟨?_, (Neg_flip_env he).mpr hA.2⟩⟩
    rcases v with j | ⟨l, s⟩
    · have hj := (sys_bv_of_pushUp (pushUp_of_neg hA.2) j).mp hv
      intro hb
      have := hb j
      simp [hj] at this
    · rw [BaseAtT_flip_sw]; exact hA.1
  · refine ⟨(IsP1_flip_env he).mpr hP1, Or.inr ⟨fun l hl => proper_flip hv (hprop l hl), ?_,
      by rw [Xab_flip_env he]; exact hX⟩⟩
    rcases v with j | ⟨l, s⟩
    · rwa [LowerOff_flip_bv]
    · simp only [IsEnv] at he
      intro hoff'
      apply hnoff
      -- before the move, the only lower switch that can be on is `(l, s)`
      have hothers : ∀ l' < i, ∀ s', (l', s') ≠ (l, s) → σ (sw l' s') = false := by
        intro l' hl' s' hne
        have := hoff' l' hl' s'
        rwa [flip_sw_sw_of_ne σ hne] at this
      by_cases hls : σ (sw l s) = false
      · intro l' hl' s'
        by_cases hne : (l', s') = (l, s)
        · simp only [Prod.mk.injEq] at hne; obtain ⟨rfl, rfl⟩ := hne; exact hls
        · exact hothers l' hl' s' hne
      · exfalso
        simp only [Bool.not_eq_false] at hls
        have hpl := hprop l he
        have hs : s = .a := by
          cases s
          · rfl
          · have := hothers l he .a (by simp); exact absurd (hpl.1 hls) (by simp [this])
          · have := hothers l he .c (by simp); exact absurd (hpl.2 hls) (by simp [this])
        subst hs
        have hc := hothers l he .c (by simp)
        rw [sys_sw_iff] at hv
        simp only [pref, hc, hls, true_iff] at hv
        have hXl : 0 < Xab σ l := by simpa using hv
        have hbetween : ∀ k, l < k → k < i → xv σ k = 0 := fun k hlk hk =>
          xv_eq_zero_of_off fun s' => hothers k hk s' (by simp [hlk.ne'])
        rw [Xab_of_between_off σ he hbetween, xv_of_P1 hP1] at hXl
        omega

lemma good_qfire {σ : Spin (AV B N)} {i : Fin N} (hX : Xab σ i ≤ 0) (hP1 : IsP1 σ i)
    (hv : sys R N σ (sw i .c)) : Good (flip σ (sw i .c)) i := by
  rw [sys_sw_iff] at hv
  simp only [pref, hP1.2.1, hP1.2.2, hP1.1, false_iff, not_not, Bool.false_eq_true,
    false_or, true_and] at hv
  obtain ⟨-, hb, hoff⟩ := hv
  refine ⟨⟨?_, ?_, ?_⟩, fun l hl => ?_, fun h => ?_, fun h => ?_⟩
  · rw [flip_sw_sw_of_ne σ (by simp)]; exact hP1.1
  · simp [hP1.2.1]
  · rw [flip_sw_sw_of_ne σ (by simp)]; exact hP1.2.2
  · rw [Proper_flip_sw_of_ne σ (ne_of_lt hl)]
    simp [Proper, hoff l hl]
  · exact absurd ((LowerOff_flip_sw_of_le σ le_rfl _).mpr hoff) h
  · exact absurd ((BaseAtT_flip_sw σ i _).mpr hb) h

lemma stuck_drop {σ : Spin (AV B N)} {i : Fin N} (hX : Xab σ i ≤ 0) (hG : Good σ i)
    (hv : sys R N σ (sw i .c)) : Stuck (flip σ (sw i .c)) i := by
  obtain ⟨hP2, hprop, hlow, hbase⟩ := hG
  rw [sys_sw_iff] at hv
  simp only [pref, hP2.2.1, hP2.2.2, hP2.1, true_iff, Bool.false_eq_true, false_or,
    true_and, not_and] at hv
  have hnc : ¬ LowClear σ i := fun h => hv hX h
  have hP1' : IsP1 (flip σ (sw i .c)) i := by
    refine ⟨?_, by simp [hP2.2.1], ?_⟩
    · rw [flip_sw_sw_of_ne σ (by simp)]; exact hP2.1
    · rw [flip_sw_sw_of_ne σ (by simp)]; exact hP2.2.2
  refine ⟨hP1', ?_⟩
  rw [BaseAtT_flip_sw, Xab_flip_sw_of_le σ le_rfl, LowerOff_flip_sw_of_le σ le_rfl]
  have hN : Neg (flip σ (sw i .c)) i ↔ Neg σ i := by
    unfold Neg
    have h : ∀ k, i < k → xv (flip σ (sw i .c)) k = xv σ k := fun k hk =>
      xv_flip_sw_of_ne σ (ne_of_gt hk) _
    constructor
    · rintro ⟨k, hk, hneg, ha⟩
      exact ⟨k, hk, (h k hk) ▸ hneg, fun l' hl' => (h l' (hk.trans hl')) ▸ ha l' hl'⟩
    · rintro ⟨k, hk, hneg, ha⟩
      exact ⟨k, hk, (h k hk).symm ▸ hneg, fun l' hl' => (h l' (hk.trans hl')).symm ▸ ha l' hl'⟩
  by_cases hb : BaseAtT σ
  · have hnoff : ¬ LowerOff σ i := fun h => hnc ⟨hb, h⟩
    exact Or.inr ⟨fun l hl => (Proper_flip_sw_of_ne σ (ne_of_lt hl) _).mpr (hprop l hl),
      hnoff, hlow hnoff⟩
  · exact Or.inl ⟨hb, hN.mpr (hbase hb)⟩

lemma not_lowClear_of_stuck {σ : Spin (AV B N)} {i : Fin N} (h : Stuck σ i) : ¬ LowClear σ i := by
  rintro ⟨hb, hoff⟩
  rcases h.2 with h | h
  · exact h.1 hb
  · exact h.2.1 hoff

/-! ### The window potential -/

open Classical in
/-- The window potential of level `i`. -/
noncomputable def winPot (σ : Spin (AV B N)) (i : Fin N) : ℕ :=
  if Xab σ i ≤ 0 then
    TQ (σ (sw i .a)) (σ (sw i .c)) (σ (sw i .d)) (decide (Good σ i)) (decide (Stuck σ i))
  else T2 (σ (sw i .a)) (σ (sw i .c)) (σ (sw i .d))

lemma winPot_le (σ : Spin (AV B N)) (i : Fin N) : winPot σ i ≤ 6 := by
  unfold winPot; split_ifs; exacts [TQ_le _ _ _ _ _, T2_le _ _ _]

/-- A switch of level exactly `i`. -/
def atLevel (i : Fin N) : AV B N → Bool
  | Sum.inl _ => false
  | Sum.inr (k, _) => decide (k = i)

/-- A switch of a level above `i`. -/
def aboveLevel (i : Fin N) : AV B N → Bool
  | Sum.inl _ => false
  | Sum.inr (k, _) => decide (i < k)

lemma upd_flip (σ : Spin (AV B N)) (i : Fin N) (s : Sw) :
    upd s (σ (sw i .a)) (σ (sw i .c)) (σ (sw i .d)) =
      (flip σ (sw i s) (sw i .a), flip σ (sw i s) (sw i .c), flip σ (sw i s) (sw i .d)) := by
  cases s <;> simp [upd, flip_sw_sw_of_ne]

lemma cur_eq (σ : Spin (AV B N)) (i : Fin N) (s : Sw) :
    cur s (σ (sw i .a)) (σ (sw i .c)) (σ (sw i .d)) = σ (sw i s) := by cases s <;> rfl

/-- **Lemma 6, potential form.** -/
lemma winPot_step (σ : Spin (AV B N)) (v : AV B N) (hv : sys R N σ v) (i : Fin N) :
    winPot (flip σ v) i + (if atLevel i v then 1 else 0) ≤
      winPot σ i + (if aboveLevel i v then 6 else 0) := by
  classical
  rcases v with j | ⟨k, s⟩
  · -- a base move
    have he : IsEnv i (bv j : AV B N) := trivial
    simp only [atLevel, aboveLevel, Bool.false_eq_true, ite_false, add_zero]
    unfold winPot
    rw [Xab_flip_env he, group_flip_env he, group_flip_env he, group_flip_env he]
    split_ifs with hX
    · apply TQ_mono
      · intro h; simpa using good_env hX hv he (by simpa using h)
      · intro h; simpa using stuck_env hv he (by simpa using h)
    · exact le_rfl
  rcases lt_trichotomy k i with hk | rfl | hk
  · -- a lower move
    have he : IsEnv i (sw k s : AV B N) := hk
    simp only [atLevel, aboveLevel, show k ≠ i from ne_of_lt hk, decide_false,
      Bool.false_eq_true, ite_false, add_zero, show ¬ i < k from not_lt.mpr hk.le]
    unfold winPot
    rw [Xab_flip_env he, group_flip_env he, group_flip_env he, group_flip_env he]
    split_ifs with hX
    · apply TQ_mono
      · intro h; simpa using good_env hX hv he (by simpa using h)
      · intro h; simpa using stuck_env hv he (by simpa using h)
    · exact le_rfl
  · -- a move of level `i`
    simp only [atLevel, aboveLevel, decide_true, ite_true, lt_irrefl, decide_false,
      Bool.false_eq_true, ite_false, add_zero]
    have hmove := hv
    rw [sys_sw_iff] at hmove
    unfold winPot
    rw [Xab_flip_sw_of_le σ le_rfl]
    split_ifs with hX
    · have key := TQ_step s (σ (sw k .a)) (σ (sw k .c)) (σ (sw k .d))
        (decide (LowClear σ k)) (decide (Good σ k)) (decide (Stuck σ k))
        (decide (Good (flip σ (sw k s)) k)) (decide (Stuck (flip σ (sw k s)) k))
        (fun h => by simpa [IsP2] using (of_decide_eq_true h).1)
        (fun h => by
          have hs := of_decide_eq_true h
          have := not_lowClear_of_stuck hs
          simpa [IsP1, this] using hs.1)
        (by
          rw [cur_eq]
          cases s <;> simp only [prefQ, pref] at hmove ⊢ <;>
            revert hmove <;> cases σ (sw k .a) <;> cases σ (sw k .c) <;> cases σ (sw k .d) <;>
            simp [hX])
        (fun h => by
          rw [upd_flip]; have := (of_decide_eq_true h).1
          simp [IsP2] at this; simp [this])
        (fun h => by
          rw [upd_flip]; have := (of_decide_eq_true h).1
          simp [IsP1] at this; simp [this])
        (fun hs hc hd ha hm => by
          subst hs
          exact decide_eq_true (good_qfire hX ⟨ha, hc, hd⟩ hv))
        (fun hs hc hg => by
          subst hs
          exact decide_eq_true (stuck_drop hX (of_decide_eq_true hg) hv))
      rw [upd_flip] at key
      exact key
    · have key := T2_step s (σ (sw k .a)) (σ (sw k .c)) (σ (sw k .d)) (by
        rw [cur_eq]
        have hX' : ¬ Xab σ k ≤ 0 := hX
        cases s <;> simp only [pref2, pref, hX', and_false, or_false, false_or] at hmove ⊢ <;>
          revert hmove <;> cases σ (sw k .a) <;> cases σ (sw k .c) <;> cases σ (sw k .d) <;>
          simp)
      rw [upd_flip] at key
      exact key
  · -- a higher move
    simp only [atLevel, aboveLevel, show k ≠ i from ne_of_gt hk, decide_false, hk,
      decide_true, Bool.false_eq_true, ite_false, ite_true, add_zero]
    have := winPot_le (flip σ (Sum.inr (k, s))) i
    omega

end FlipNCP.Hardness.Amp
