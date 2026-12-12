import FlipNCP.Hardness.Model

/-!
# The ordered amplifier `A(N; S)` as a rule system (paper: `sec:P:amplifier`, `app:amplifier`)

The paper's proof of Theorem A (`lem:amplifier`) uses the weights only through Lemmas 1 and 2
(`cl:switch-rules`, `cl:base-rule`). This file defines the *rule system* of those two lemmas,
on the vertex type `B ⊕ (Fin N × Sw)`: a base `B` with an arbitrary flip system `R` and
designated state `t ≡ -1` (all `false`; the paper gauges `t` to `-1`), and `N` groups
`(a_i, c_i, d_i)`. Level `i` is `i : Fin N` (0-based; a larger index is a higher level).

* `xv σ i = σ_a + σ_c - 2σ_d`, `Xab σ i = X_{>i} = ∑_{k>i} x_k`.
* `LowClear σ i` is the paper's `M_i = 0`: the base is at `t` and every switch below
  level `i` is `-1`.
* Rules (Lemma 1): `a_i` prefers `+` iff `c_i = +` or `X ≤ 0`; `c_i` prefers `+` iff `d_i = +`
  or (`a_i = +`, `X ≤ 0` and `M = 0`); `d_i` prefers `+` iff `c_i = +` and `X ≤ 0`. A switch
  may flip iff it is not in its preferred state.
* Base rule (Lemma 2): if every group is off (`x_i = 0`), a base vertex may flip iff `R` allows
  it; otherwise the top level `k` with `x_k ≠ 0` pushes the base to `-1` if `x_k > 0` and to
  `+1` if `x_k < 0`.

`Amp.sys R N` is this flip system. `FlipNCP/Hardness/Amplifier/Weights.lean` shows that the
weighted instance of the paper realises it (Lemmas 1 and 2).
-/

set_option linter.unusedSectionVars false

open Finset

namespace FlipNCP.Hardness.Amp

/-- The three switches of a group. -/
inductive Sw | a | c | d
  deriving DecidableEq, Repr

instance : Fintype Sw := ⟨{.a, .c, .d}, by intro x; cases x <;> simp⟩

variable {B : Type*} [Fintype B] [DecidableEq B] {N : ℕ}

/-- Vertices of `A(N; S)`. -/
abbrev AV (B : Type*) (N : ℕ) := B ⊕ (Fin N × Sw)

/-- A base vertex. -/
abbrev bv (j : B) : AV B N := Sum.inl j
/-- A switch. -/
abbrev sw (i : Fin N) (s : Sw) : AV B N := Sum.inr (i, s)

section Defs
variable (σ : Spin (AV B N))

/-- `x_i = σ_{a_i} + σ_{c_i} - 2σ_{d_i}`. -/
def xv (i : Fin N) : ℤ := sgn (σ (sw i .a)) + sgn (σ (sw i .c)) - 2 * sgn (σ (sw i .d))

/-- `X_{>i}`. -/
def Xab (i : Fin N) : ℤ := ∑ k, if i < k then xv σ k else 0

/-- The base is at its designated state `t ≡ -1`. -/
def BaseAtT : Prop := ∀ j : B, σ (bv j) = false

/-- All switches below level `i` are `-1`. -/
def LowerOff (i : Fin N) : Prop := ∀ l < i, ∀ s, σ (sw l s) = false

/-- `M_i = 0`. -/
def LowClear (i : Fin N) : Prop := BaseAtT σ ∧ LowerOff σ i

/-- Every group is off. -/
def AllOff : Prop := ∀ i, xv σ i = 0

/-- The top non-zero level has `x > 0`: the base is pushed to `-1`. -/
def PushDown : Prop := ∃ k, 0 < xv σ k ∧ ∀ l, k < l → xv σ l = 0

/-- The top non-zero level has `x < 0`: the base is pushed to `+1`. -/
def PushUp : Prop := ∃ k, xv σ k < 0 ∧ ∀ l, k < l → xv σ l = 0

/-- The preferred value (`True` = `+1`) of a switch (Lemma 1). -/
def pref (i : Fin N) : Sw → Prop
  | .a => σ (sw i .c) = true ∨ Xab σ i ≤ 0
  | .c => σ (sw i .d) = true ∨ (σ (sw i .a) = true ∧ Xab σ i ≤ 0 ∧ LowClear σ i)
  | .d => σ (sw i .c) = true ∧ Xab σ i ≤ 0

end Defs

/-- The rule system of Lemmas 1 and 2. -/
def sys (R : FlipSys B) (N : ℕ) : FlipSys (AV B N)
  | σ, Sum.inl j => (AllOff σ ∧ R (fun j => σ (bv j)) j) ∨ (PushDown σ ∧ σ (bv j) = true) ∨
      (PushUp σ ∧ σ (bv j) = false)
  | σ, Sum.inr (i, s) => (σ (sw i s) = true ↔ ¬ pref σ i s)

/-- The base part of a state. -/
def baseOf (σ : Spin (AV B N)) : Spin B := fun j => σ (bv j)

/-- The designated state of the base. -/
def tB : Spin B := fun _ => false

/-! ### Groups -/

/-- The function `(a, c, d) ↦ a + c - 2d` on spins. -/
def xf (a c d : Bool) : ℤ := sgn a + sgn c - 2 * sgn d

lemma xv_eq (σ : Spin (AV B N)) (i : Fin N) :
    xv σ i = xf (σ (sw i .a)) (σ (sw i .c)) (σ (sw i .d)) := rfl

/-- A group is proper (`P_0, …, P_3`): `c → a` and `d → c`. -/
def Proper (σ : Spin (AV B N)) (i : Fin N) : Prop :=
  (σ (sw i .c) = true → σ (sw i .a) = true) ∧ (σ (sw i .d) = true → σ (sw i .c) = true)

/-- `P_2 = (+, +, -)`. -/
def IsP2 (σ : Spin (AV B N)) (i : Fin N) : Prop :=
  σ (sw i .a) = true ∧ σ (sw i .c) = true ∧ σ (sw i .d) = false

/-- `P_1 = (+, -, -)`. -/
def IsP1 (σ : Spin (AV B N)) (i : Fin N) : Prop :=
  σ (sw i .a) = true ∧ σ (sw i .c) = false ∧ σ (sw i .d) = false

lemma xf_cases (a c d : Bool) :
    xf a c d = 0 ∨ xf a c d = 2 ∨ xf a c d = 4 ∨ xf a c d = -2 ∨ xf a c d = -4 := by
  cases a <;> cases c <;> cases d <;> simp [xf]

lemma xf_eq_zero_iff (a c d : Bool) : xf a c d = 0 ↔ a = c ∧ c = d := by
  cases a <;> cases c <;> cases d <;> simp [xf]

lemma xf_nonneg_of_proper (a c d : Bool) (h1 : c = true → a = true) (h2 : d = true → c = true) :
    0 ≤ xf a c d := by
  cases a <;> cases c <;> cases d <;> simp_all [xf]

lemma xv_nonneg {σ : Spin (AV B N)} {i : Fin N} (h : Proper σ i) : 0 ≤ xv σ i :=
  xf_nonneg_of_proper _ _ _ h.1 h.2

lemma xv_of_P2 {σ : Spin (AV B N)} {i : Fin N} (h : IsP2 σ i) : xv σ i = 4 := by
  simp [xv_eq, h.1, h.2.1, h.2.2, xf]

lemma xv_of_P1 {σ : Spin (AV B N)} {i : Fin N} (h : IsP1 σ i) : xv σ i = 2 := by
  simp [xv_eq, h.1, h.2.1, h.2.2, xf]

lemma xv_eq_zero_of_off {σ : Spin (AV B N)} {i : Fin N} (h : ∀ s, σ (sw i s) = false) :
    xv σ i = 0 := by
  simp [xv_eq, h, xf]

/-! ### Effect of flips -/

section FlipLemmas
variable (σ : Spin (AV B N))

@[simp] lemma flip_bv_sw (j : B) (i : Fin N) (s : Sw) : flip σ (bv j) (sw i s) = σ (sw i s) :=
  flip_of_ne σ (by simp)

lemma flip_sw_sw_of_ne {k i : Fin N} {s s' : Sw} (h : (i, s') ≠ (k, s)) :
    flip σ (sw k s) (sw i s') = σ (sw i s') :=
  flip_of_ne σ (by simpa using h)

@[simp] lemma flip_sw_bv (k : Fin N) (s : Sw) (j : B) : flip σ (sw k s) (bv j) = σ (bv j) :=
  flip_of_ne σ (by simp)

lemma flip_sw_other_level {k i : Fin N} (h : i ≠ k) (s s' : Sw) :
    flip σ (sw k s) (sw i s') = σ (sw i s') :=
  flip_sw_sw_of_ne σ (by simp [h])

@[simp] lemma xv_flip_bv (j : B) (i : Fin N) : xv (flip σ (bv j)) i = xv σ i := by
  simp [xv]

lemma xv_flip_sw_of_ne {k i : Fin N} (h : i ≠ k) (s : Sw) : xv (flip σ (sw k s)) i = xv σ i := by
  simp [xv, flip_sw_other_level σ h]

@[simp] lemma Xab_flip_bv (j : B) (i : Fin N) : Xab (flip σ (bv j)) i = Xab σ i := by
  simp [Xab]

lemma Xab_flip_sw_of_le {k i : Fin N} (h : k ≤ i) (s : Sw) : Xab (flip σ (sw k s)) i = Xab σ i := by
  unfold Xab
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with hl
  · exact xv_flip_sw_of_ne σ (by intro e; subst e; exact absurd h (not_le.mpr hl)) s
  · rfl

@[simp] lemma BaseAtT_flip_sw (k : Fin N) (s : Sw) : BaseAtT (flip σ (sw k s)) ↔ BaseAtT σ := by
  simp [BaseAtT]

lemma LowerOff_flip_bv (j : B) (i : Fin N) : LowerOff (flip σ (bv j)) i ↔ LowerOff σ i := by
  simp [LowerOff]

lemma LowerOff_flip_sw_of_le {k i : Fin N} (h : i ≤ k) (s : Sw) :
    LowerOff (flip σ (sw k s)) i ↔ LowerOff σ i := by
  unfold LowerOff
  have : ∀ l < i, ∀ s', flip σ (sw k s) (sw l s') = σ (sw l s') := fun l hl s' =>
    flip_sw_other_level σ (by intro e; subst e; exact absurd h (not_le.mpr hl)) s s'
  constructor
  · intro H l hl s'; rw [← this l hl s']; exact H l hl s'
  · intro H l hl s'; rw [this l hl s']; exact H l hl s'

lemma LowClear_flip_sw_of_le {k i : Fin N} (h : i ≤ k) (s : Sw) :
    LowClear (flip σ (sw k s)) i ↔ LowClear σ i := by
  unfold LowClear; rw [BaseAtT_flip_sw, LowerOff_flip_sw_of_le σ h]

@[simp] lemma AllOff_flip_bv (j : B) : AllOff (flip σ (bv j)) ↔ AllOff σ := by simp [AllOff]
@[simp] lemma PushDown_flip_bv (j : B) : PushDown (flip σ (bv j)) ↔ PushDown σ := by
  simp [PushDown]
@[simp] lemma PushUp_flip_bv (j : B) : PushUp (flip σ (bv j)) ↔ PushUp σ := by simp [PushUp]

/-- Flipping a switch of level `k` does not change groups of other levels. -/
lemma Proper_flip_sw_of_ne {k i : Fin N} (h : i ≠ k) (s : Sw) :
    Proper (flip σ (sw k s)) i ↔ Proper σ i := by
  simp [Proper, flip_sw_other_level σ h]

@[simp] lemma Proper_flip_bv (j : B) (i : Fin N) : Proper (flip σ (bv j)) i ↔ Proper σ i := by
  simp [Proper]

end FlipLemmas

/-! ### Basic facts about `X_{>i}` -/

lemma Xab_nonneg {σ : Spin (AV B N)} {i : Fin N} (h : ∀ k, i < k → Proper σ k) :
    0 ≤ Xab σ i :=
  Finset.sum_nonneg fun k _ => by split_ifs with hk; exacts [xv_nonneg (h k hk), le_rfl]

lemma xv_le_Xab {σ : Spin (AV B N)} {i k : Fin N} (hik : i < k) (h : ∀ k, i < k → Proper σ k) :
    xv σ k ≤ Xab σ i := by
  unfold Xab
  have := Finset.single_le_sum (f := fun l => if i < l then xv σ l else 0)
    (fun l _ => by split_ifs with hl; exacts [xv_nonneg (h l hl), le_rfl])
    (Finset.mem_univ k)
  simpa [hik] using this

lemma xv_eq_zero_of_Xab_eq_zero {σ : Spin (AV B N)} {i k : Fin N} (hik : i < k)
    (h : ∀ k, i < k → Proper σ k) (h0 : Xab σ i = 0) : xv σ k = 0 :=
  le_antisymm (h0 ▸ xv_le_Xab hik h) (xv_nonneg (h k hik))

/-- For `l < i`: `X_{>l} = ∑_{l<k<i} x_k + x_i + X_{>i}`. -/
lemma Xab_split (σ : Spin (AV B N)) {l i : Fin N} (hli : l < i) :
    Xab σ l = (∑ k, if l < k ∧ k < i then xv σ k else 0) + xv σ i + Xab σ i := by
  unfold Xab
  have : ∀ k : Fin N, (if l < k then xv σ k else 0) =
      (if l < k ∧ k < i then xv σ k else 0) + (if k = i then xv σ k else 0) +
        (if i < k then xv σ k else 0) := by
    intro k
    rcases lt_trichotomy k i with h | rfl | h
    · simp [h, not_lt.mpr h.le, h.ne]
    · simp [hli]
    · simp [h, h.ne', not_lt.mpr h.le, hli.trans h]
  rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq']
  simp

/-- If all groups strictly between `l` and `i` are off, `X_{>l} = x_i + X_{>i}`. -/
lemma Xab_of_between_off (σ : Spin (AV B N)) {l i : Fin N} (hli : l < i)
    (h : ∀ k, l < k → k < i → xv σ k = 0) : Xab σ l = xv σ i + Xab σ i := by
  rw [Xab_split σ hli]
  have : (∑ k, if l < k ∧ k < i then xv σ k else 0) = 0 :=
    Finset.sum_eq_zero fun k _ => by split_ifs with hk; exacts [h k hk.1 hk.2, rfl]
  rw [this, zero_add]

/-- If all groups strictly between `l` and `i` are proper, `X_{>l} ≥ x_i + X_{>i}`. -/
lemma Xab_ge_of_between_proper (σ : Spin (AV B N)) {l i : Fin N} (hli : l < i)
    (h : ∀ k, l < k → k < i → Proper σ k) : xv σ i + Xab σ i ≤ Xab σ l := by
  rw [Xab_split σ hli]
  have : 0 ≤ (∑ k, if l < k ∧ k < i then xv σ k else 0) :=
    Finset.sum_nonneg fun k _ => by split_ifs with hk; exacts [xv_nonneg (h k hk.1 hk.2), le_rfl]
  linarith

/-! ### The three base regimes -/

lemma allOff_or_push (σ : Spin (AV B N)) : AllOff σ ∨ PushDown σ ∨ PushUp σ := by
  by_cases h : AllOff σ
  · exact Or.inl h
  · right
    simp only [AllOff, not_forall] at h
    let s := Finset.univ.filter fun k => xv σ k ≠ 0
    have hs : s.Nonempty := by
      obtain ⟨k, hk⟩ := h; exact ⟨k, by simp [s, hk]⟩
    let k := s.max' hs
    have hk : xv σ k ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hs)).2
    have habove : ∀ l, k < l → xv σ l = 0 := by
      intro l hl; by_contra hne
      exact absurd (s.le_max' l (by simp [s, hne])) (not_le.mpr hl)
    rcases lt_or_gt_of_ne hk with hneg | hpos
    · exact Or.inr ⟨k, hneg, habove⟩
    · exact Or.inl ⟨k, hpos, habove⟩

lemma top_unique {σ : Spin (AV B N)} {k k' : Fin N} (hk : xv σ k ≠ 0) (hk' : xv σ k' ≠ 0)
    (ha : ∀ l, k < l → xv σ l = 0) (ha' : ∀ l, k' < l → xv σ l = 0) : k = k' := by
  rcases lt_trichotomy k k' with h | h | h
  · exact absurd (ha k' h) hk'
  · exact h
  · exact absurd (ha' k h) hk

lemma not_allOff_of_pushDown {σ : Spin (AV B N)} (h : PushDown σ) : ¬ AllOff σ := by
  obtain ⟨k, hk, -⟩ := h; intro H; have := H k; omega

lemma not_allOff_of_pushUp {σ : Spin (AV B N)} (h : PushUp σ) : ¬ AllOff σ := by
  obtain ⟨k, hk, -⟩ := h; intro H; have := H k; omega

lemma not_pushUp_of_pushDown {σ : Spin (AV B N)} (h : PushDown σ) : ¬ PushUp σ := by
  obtain ⟨k, hk, ha⟩ := h; rintro ⟨k', hk', ha'⟩
  have := top_unique (ne_of_gt hk) (ne_of_lt hk') ha ha'; subst this; omega

/-- If all groups are proper and some group is on, the base is pushed down. -/
lemma pushDown_of_proper {σ : Spin (AV B N)} (hP : ∀ i, Proper σ i) {i : Fin N}
    (hi : xv σ i ≠ 0) : PushDown σ := by
  rcases allOff_or_push σ with h | h | ⟨k, hk, -⟩
  · exact absurd (h i) hi
  · exact h
  · exact absurd (xv_nonneg (hP k)) (not_le.mpr hk)

/-! ### Rules, unfolded -/

section RuleLemmas
variable {R : FlipSys B} {σ : Spin (AV B N)}

lemma sys_sw_iff (i : Fin N) (s : Sw) :
    sys R N σ (sw i s) ↔ (σ (sw i s) = true ↔ ¬ pref σ i s) := Iff.rfl

lemma sys_bv_iff (j : B) :
    sys R N σ (bv j) ↔ (AllOff σ ∧ R (baseOf σ) j) ∨ (PushDown σ ∧ σ (bv j) = true) ∨
      (PushUp σ ∧ σ (bv j) = false) := Iff.rfl

/-- Under `PushDown`, a base vertex may flip iff it is `+1`. -/
lemma sys_bv_of_pushDown (h : PushDown σ) (j : B) : sys R N σ (bv j) ↔ σ (bv j) = true := by
  rw [sys_bv_iff]
  have h1 := not_allOff_of_pushDown h
  have h2 := not_pushUp_of_pushDown h
  tauto

/-- Under `PushUp`, a base vertex may flip iff it is `-1`. -/
lemma sys_bv_of_pushUp (h : PushUp σ) (j : B) : sys R N σ (bv j) ↔ σ (bv j) = false := by
  rw [sys_bv_iff]
  have h1 := not_allOff_of_pushUp h
  have h2 : ¬ PushDown σ := fun h' => not_pushUp_of_pushDown h' h
  tauto

/-- When all groups are off, the base runs as `R`. -/
lemma sys_bv_of_allOff (h : AllOff σ) (j : B) : sys R N σ (bv j) ↔ R (baseOf σ) j := by
  rw [sys_bv_iff]
  have h1 : ¬ PushDown σ := fun h' => not_allOff_of_pushDown h' h
  have h2 : ¬ PushUp σ := fun h' => not_allOff_of_pushUp h' h
  tauto

end RuleLemmas

/-! ### Lemma 3: a proper group stays proper -/

/-- **Lemma 3.** An allowed flip keeps every proper group proper. -/
lemma proper_flip {R : FlipSys B} {σ : Spin (AV B N)} {v : AV B N} (hv : sys R N σ v)
    {i : Fin N} (hi : Proper σ i) : Proper (flip σ v) i := by
  rcases v with j | ⟨k, s⟩
  · simpa using hi
  by_cases hki : i = k
  · subst hki
    rw [sys_sw_iff] at hv
    unfold Proper at hi ⊢
    obtain ⟨h1, h2⟩ := hi
    cases s <;> simp only [pref] at hv <;>
      simp only [flip_self, flip_sw_sw_of_ne σ (show (i, Sw.a) ≠ (i, Sw.c) by simp),
        flip_sw_sw_of_ne σ (show (i, Sw.a) ≠ (i, Sw.d) by simp),
        flip_sw_sw_of_ne σ (show (i, Sw.c) ≠ (i, Sw.a) by simp),
        flip_sw_sw_of_ne σ (show (i, Sw.c) ≠ (i, Sw.d) by simp),
        flip_sw_sw_of_ne σ (show (i, Sw.d) ≠ (i, Sw.a) by simp),
        flip_sw_sw_of_ne σ (show (i, Sw.d) ≠ (i, Sw.c) by simp)] <;>
      revert h1 h2 hv <;>
      cases σ (sw i .a) <;> cases σ (sw i .c) <;> cases σ (sw i .d) <;> simp_all
  · exact (Proper_flip_sw_of_ne σ hki s).mpr hi

lemma proper_final {R : FlipSys B} :
    ∀ {σ : Spin (AV B N)} {vs : List (AV B N)}, IsRun (sys R N) σ vs →
      ∀ {i : Fin N}, Proper σ i → Proper (final σ vs) i
  | _, [], _, _, h => h
  | _, _ :: _, hr, _, h => proper_final hr.2 (proper_flip hr.1 h)

end FlipNCP.Hardness.Amp
