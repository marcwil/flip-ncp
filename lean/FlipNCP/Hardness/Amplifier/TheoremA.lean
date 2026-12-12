import FlipNCP.Hardness.Amplifier.Upper

/-!
# Theorem A for the rule system (paper: `lem:amplifier`)

`2^N L_t(S) ≤ Λ_any(A(N;S)) ≤ 7^N(|S|+1) + 2^N(L_t(S)+|S|) + Λ_any(S)`.

* Upper bound: `lam_le_rules` (see `Upper.lean` for the structure of the proof).
* Lower bound: `lam_ge_rules`. Start with all groups in `P_0` and the base at `t`; recursively,
  `R_{i+1} = R_i; U_1; reset; U_2; U_3; R_i` where *reset* takes every lower group
  `P_3 → P_2 → P_1 → P_0` and flips every base vertex at `+1` back (`exists_run_ge`).
-/

set_option linter.unusedSectionVars false

open Finset Classical

namespace FlipNCP.Hardness.Amp

variable {B : Type*} [Fintype B] [DecidableEq B] {N : ℕ} {R : FlipSys B}

/-! ### Base flips -/

/-- How many more flips the push direction allows the base. -/
noncomputable def pushCount (σ : Spin (AV B N)) : ℕ :=
  if PushDown σ then (univ.filter fun j => σ (bv j) = true).card
  else if PushUp σ then (univ.filter fun j => σ (bv j) = false).card else 0

lemma pushCount_le (σ : Spin (AV B N)) : pushCount σ ≤ Fintype.card B := by
  unfold pushCount
  split_ifs
  · exact (card_filter_le _ _).trans (by simp)
  · exact (card_filter_le _ _).trans (by simp)
  · exact Nat.zero_le _

/-- The allowance for the current free period. -/
noncomputable def aAllow (R : FlipSys B) (σ : Spin (AV B N)) : ℕ :=
  if Jreg σ then (if AllOff σ then lamFrom R (baseOf σ) else 0) else lam R

lemma aAllow_le (hR : Bounded R) (σ : Spin (AV B N)) : aAllow R σ ≤ lam R := by
  unfold aAllow; split_ifs
  · exact lamFrom_le_lam hR _
  · exact Nat.zero_le _
  · exact le_rfl

lemma baseOf_flip_bv (σ : Spin (AV B N)) (j : B) :
    baseOf (flip σ (bv j)) = flip (baseOf σ) j := by
  funext j'; by_cases h : j' = j
  · subst h; simp [baseOf]
  · simp [baseOf, flip_of_ne _ h, flip_of_ne σ (show bv j' ≠ (bv j : AV B N) by simpa)]

lemma baseOf_flip_sw (σ : Spin (AV B N)) (k : Fin N) (s : Sw) :
    baseOf (flip σ (sw k s)) = baseOf σ := by
  funext j; simp [baseOf]

lemma card_filter_flip (σ : Spin (AV B N)) (j : B) (b : Bool) (hj : σ (bv j) = b) :
    (univ.filter fun j' => flip σ (bv j) (bv j') = b).card + 1 =
      (univ.filter fun j' => σ (bv j') = b).card := by
  have : (univ.filter fun j' => flip σ (bv j) (bv j') = b) =
      (univ.filter fun j' => σ (bv j') = b).erase j := by
    ext j'
    by_cases h : j' = j
    · subst h; simp [hj]
    · simp [h, flip_of_ne σ (show bv j' ≠ (bv j : AV B N) by simpa)]
  rw [this, card_erase_of_mem (by simp [hj])]
  have : 0 < (univ.filter fun j' => σ (bv j') = b).card := card_pos.mpr ⟨j, by simp [hj]⟩
  omega

lemma xf_upd_ne_zero (s : Sw) (a c d : Bool) (h : xf a c d = 0) :
    xf (upd s a c d).1 (upd s a c d).2.1 (upd s a c d).2.2 ≠ 0 := by
  revert h; revert a c d; cases s <;> decide

/-- **The accounting.** -/
lemma length_le_aux (hR : Bounded R) :
    ∀ {σ : Spin (AV B N)} {vs : List (AV B N)}, IsRun (sys R N) σ vs →
      vs.length ≤ (vs.filter Sum.isRight).length * (1 + Fintype.card B) + pushCount σ +
        aAllow R σ + u3Count σ vs * lamFrom R tB
  | _, [], _ => Nat.zero_le _
  | σ, v :: vs, hr => by
    have ih := length_le_aux hR hr.2
    have hv := hr.1
    simp only [u3Count, countW_cons] at ih ⊢
    rcases v with j | ⟨k, s⟩
    · -- a base move
      simp only [List.filter_cons, Sum.isRight_inl, Bool.false_eq_true, ite_false,
        List.length_cons, IsU3J, ite_false, zero_add] at ih ⊢
      have hstep : pushCount (flip σ (bv j)) + aAllow R (flip σ (bv j)) + 1 ≤
          pushCount σ + aAllow R σ := by
        rcases allOff_or_push σ with h | h | h
        · have hJ := jreg_of_allOff h
          have hJ' := jreg_flip hJ hv
          have hr' := (sys_bv_of_allOff h j).mp hv
          have h' : AllOff (flip σ (bv j)) := (AllOff_flip_bv σ j).mpr h
          have n1 : ¬ PushDown σ := fun h'' => not_allOff_of_pushDown h'' h
          have n2 : ¬ PushUp σ := fun h'' => not_allOff_of_pushUp h'' h
          have n3 : ¬ PushDown (flip σ (bv j)) := fun h'' => not_allOff_of_pushDown h'' h'
          have n4 : ¬ PushUp (flip σ (bv j)) := fun h'' => not_allOff_of_pushUp h'' h'
          have e1 : pushCount σ = 0 := by simp only [pushCount, n1, n2, ite_false]
          have e2 : pushCount (flip σ (bv j)) = 0 := by simp only [pushCount, n3, n4, ite_false]
          simp only [aAllow, hJ, hJ', h, h', ite_true, e1, e2, zero_add, baseOf_flip_bv]
          exact lamFrom_flip_add_one_le hR hr'
        · have hj := (sys_bv_of_pushDown h j).mp hv
          have hpd : PushDown (flip σ (bv j)) := (PushDown_flip_bv σ j).mpr h
          have e1 : pushCount σ = (univ.filter fun j' => σ (bv j') = true).card := by
            simp [pushCount, h]
          have e2 : pushCount (flip σ (bv j)) =
              (univ.filter fun j' => flip σ (bv j) (bv j') = true).card := by
            simp [pushCount, hpd]
          have e3 := card_filter_flip σ j true hj
          have hna := not_allOff_of_pushDown h
          have ha : aAllow R (flip σ (bv j)) ≤ aAllow R σ := by
            unfold aAllow
            by_cases hJ' : Jreg (flip σ (bv j))
            · have : ¬ AllOff (flip σ (bv j)) := fun h' => hna ((AllOff_flip_bv σ j).mp h')
              simp [hJ', this]
            · have hJ : ¬ Jreg σ := fun hJ => hJ' (jreg_flip hJ hv)
              simp [hJ, hJ']
          omega
        · have hj := (sys_bv_of_pushUp h j).mp hv
          have hpu : PushUp (flip σ (bv j)) := (PushUp_flip_bv σ j).mpr h
          have hnd : ¬ PushDown σ := fun h' => not_pushUp_of_pushDown h' h
          have hnd' : ¬ PushDown (flip σ (bv j)) := fun h' => not_pushUp_of_pushDown h' hpu
          have e1 : pushCount σ = (univ.filter fun j' => σ (bv j') = false).card := by
            simp [pushCount, h, hnd]
          have e2 : pushCount (flip σ (bv j)) =
              (univ.filter fun j' => flip σ (bv j) (bv j') = false).card := by
            simp [pushCount, hpu, hnd']
          have e3 := card_filter_flip σ j false hj
          have hna := not_allOff_of_pushUp h
          have ha : aAllow R (flip σ (bv j)) ≤ aAllow R σ := by
            unfold aAllow
            by_cases hJ' : Jreg (flip σ (bv j))
            · have : ¬ AllOff (flip σ (bv j)) := fun h' => hna ((AllOff_flip_bv σ j).mp h')
              simp [hJ', this]
            · have hJ : ¬ Jreg σ := fun hJ => hJ' (jreg_flip hJ hv)
              simp [hJ, hJ']
          omega
      have := Nat.le_add_right (pushCount (flip σ (bv j)) + aAllow R (flip σ (bv j))) 0
      nlinarith [ih, hstep]
    · -- a switch move
      simp only [List.filter_cons, Sum.isRight_inr, ite_true, List.length_cons] at ih ⊢
      have hpc := pushCount_le (flip σ (sw k s))
      have hstep : aAllow R (flip σ (sw k s)) ≤
          aAllow R σ + (if IsU3J σ (sw k s) then 1 else 0) * lamFrom R tB := by
        by_cases hJ : Jreg σ
        · have hJ' := jreg_flip hJ hv
          by_cases hoff' : AllOff (flip σ (sw k s))
          · have hoff : ¬ AllOff σ := by
              intro h
              have h1 := hoff' k
              rw [xv_flip_self] at h1
              exact xf_upd_ne_zero s _ _ _ (h k) h1
            obtain ⟨rfl, hP2, hb⟩ := freeStart hJ hv hoff'
            have hU : IsU3J σ (sw k .d) := ⟨hJ, rfl, hP2⟩
            have hbase : baseOf (flip σ (sw k .d)) = tB := by
              rw [baseOf_flip_sw]; funext j; exact hb j
            simp [aAllow, hJ', hoff', hbase, hU]
          · simp [aAllow, hJ', hoff']
        · unfold aAllow
          simp only [hJ, ite_false]
          split_ifs <;>
            nlinarith [lamFrom_le_lam hR (baseOf (flip σ (sw k s))), Nat.zero_le (lamFrom R tB)]
      have : (if IsU3J σ (sw k s) then 1 else 0) * lamFrom R tB +
          countW (fun σ v => if IsU3J σ v then 1 else 0) (flip σ (sw k s)) vs * lamFrom R tB =
          ((if IsU3J σ (sw k s) then 1 else 0) +
            countW (fun σ v => if IsU3J σ v then 1 else 0) (flip σ (sw k s)) vs) *
            lamFrom R tB := by ring
      nlinarith [ih, hstep, hpc]

/-- **Theorem A, upper bound (rule system).** -/
theorem length_le_rules (hR : Bounded R) {σ : Spin (AV B N)} {vs : List (AV B N)}
    (h : IsRun (sys R N) σ vs) :
    vs.length ≤ 7 ^ N * (Fintype.card B + 1) + 2 ^ N * (lamFrom R tB + Fintype.card B) +
      lam R := by
  have h1 := length_le_aux hR h
  have hK := switchFlips_add_one_le h
  have hU := u3Count_add_one_le h
  have hp := pushCount_le σ
  have ha := aAllow_le hR σ
  have e1 := Nat.mul_le_mul_right (1 + Fintype.card B) hK
  have e2 := Nat.mul_le_mul_right (lamFrom R tB) hU
  nlinarith

theorem bounded_rules (hR : Bounded R) : Bounded (sys R N) :=
  ⟨_, fun _ _ h => length_le_rules hR h⟩

theorem lam_le_rules (hR : Bounded R) :
    lam (sys R N) ≤ 7 ^ N * (Fintype.card B + 1) + 2 ^ N * (lamFrom R tB + Fintype.card B) +
      lam R :=
  lam_le _ fun _ _ h => length_le_rules hR h

end FlipNCP.Hardness.Amp

/-! ### Lower bound -/

namespace FlipNCP.Hardness.Amp

variable {B : Type*} [Fintype B] [DecidableEq B] {N : ℕ} {R : FlipSys B}

lemma proper_of_xv_zero {σ : Spin (AV B N)} {k : Fin N} (h : xv σ k = 0) : Proper σ k := by
  have := (xf_eq_zero_iff _ _ _).mp h
  unfold Proper; rw [this.1, this.2]; simp

/-- While all groups are off, base runs of `R` are runs of the amplifier. -/
lemma isRun_base_of_allOff :
    ∀ (σ : Spin (AV B N)) (l : List B), AllOff σ → IsRun R (baseOf σ) l →
      IsRun (sys R N) σ (l.map bv)
  | _, [], _, _ => trivial
  | σ, j :: l, hoff, hr => by
    refine ⟨(sys_bv_of_allOff hoff j).mpr hr.1, ?_⟩
    apply isRun_base_of_allOff _ l ((AllOff_flip_bv σ j).mpr hoff)
    rw [baseOf_flip_bv]; exact hr.2

/-- The three flips that take a group from `P_3` to `P_0`. -/
def tri (l : Fin N) : List (AV B N) := [sw l .d, sw l .c, sw l .a]

lemma xab_pos_of {σ : Spin (AV B N)} {L l : Fin N} (hl : l < L) (hP : ∀ k, Proper σ k)
    (hL : IsP1 σ L) : 0 < Xab σ l := by
  have h1 := Xab_ge_of_between_proper σ hl (fun k _ _ => hP k)
  have h2 := Xab_nonneg (σ := σ) (i := L) (fun k _ => hP k)
  rw [xv_of_P1 hL] at h1; omega

/-- Resetting lower groups from `P_3` to `P_0` while level `L` is in `P_1`. -/
lemma reset_run (L : Fin N) :
    ∀ (ls : List (Fin N)) (τ : Spin (AV B N)), ls.Nodup → (∀ l ∈ ls, l < L) →
      (∀ l ∈ ls, ∀ s, τ (sw l s) = true) → (∀ k, Proper τ k) → IsP1 τ L →
      IsRun (sys R N) τ (ls.flatMap tri) ∧
        ∀ x, final τ (ls.flatMap tri) x =
          if (∃ l ∈ ls, ∃ s, x = sw l s) then false else τ x
  | [], τ, _, _, _, _, _ => ⟨trivial, fun x => by simp⟩
  | l :: ls, τ, hnd, hlt, htrue, hP, hL => by
    rw [List.nodup_cons] at hnd
    have hl : l < L := hlt l (by simp)
    have hlL : l ≠ L := ne_of_lt hl
    have ha := htrue l (by simp) .a
    have hc := htrue l (by simp) .c
    have hd := htrue l (by simp) .d
    -- the three steps
    let τ1 := flip τ (sw l .d)
    let τ2 := flip τ1 (sw l .c)
    let τ3 := flip τ2 (sw l .a)
    have hX : 0 < Xab τ l := xab_pos_of hl hP hL
    have hX1 : Xab τ1 l = Xab τ l := Xab_flip_sw_of_le τ le_rfl _
    have hX2 : Xab τ2 l = Xab τ l := (Xab_flip_sw_of_le τ1 le_rfl _).trans hX1
    have h1c : τ1 (sw l .c) = true := by
      simp only [τ1]; rw [flip_sw_sw_of_ne τ (show (l, Sw.c) ≠ (l, Sw.d) by simp)]; exact hc
    have h1d : τ1 (sw l .d) = false := by simp [τ1, hd]
    have h2a : τ2 (sw l .a) = true := by
      simp only [τ2, τ1]
      rw [flip_sw_sw_of_ne _ (show (l, Sw.a) ≠ (l, Sw.c) by simp),
        flip_sw_sw_of_ne _ (show (l, Sw.a) ≠ (l, Sw.d) by simp)]; exact ha
    have h2c : τ2 (sw l .c) = false := by simp [τ2, h1c]
    have s1 : sys R N τ (sw l .d) := by
      rw [sys_sw_iff]; simp only [pref, hd, hc, true_and, true_iff, not_le]; exact hX
    have s2 : sys R N τ1 (sw l .c) := by
      rw [sys_sw_iff]; simp only [pref, h1c, h1d, hX1, true_iff, Bool.false_eq_true, false_or,
        not_and, not_le]
      intro _ _; exact absurd hX (by omega)
    have s3 : sys R N τ2 (sw l .a) := by
      rw [sys_sw_iff]; simp only [pref, h2a, h2c, hX2, true_iff, Bool.false_eq_true, false_or,
        not_le]; exact hX
    have hτ3 : ∀ x, τ3 x = if (∃ s, x = sw l s) then false else τ x := by
      intro x
      simp only [τ3, τ2, τ1, flip_apply]
      by_cases h1 : x = sw l .a
      · subst h1; simp [ha]
      by_cases h2 : x = sw l .c
      · subst h2; simp [hc]
      by_cases h3 : x = sw l .d
      · subst h3; simp [hd]
      have : ¬ ∃ s, x = sw l s := by
        rintro ⟨s, rfl⟩; cases s <;> simp_all
      simp [h1, h2, h3, this]
    have hP3 : ∀ k, Proper τ3 k := fun k =>
      proper_flip s3 (proper_flip s2 (proper_flip s1 (hP k)))
    have hL3 : IsP1 τ3 L := by
      unfold IsP1 at hL ⊢
      simp only [hτ3]
      have : ∀ s, ¬ ∃ s', (sw L s : AV B N) = sw l s' := fun s ⟨s', h⟩ => by
        simp only [Sum.inr.injEq, Prod.mk.injEq] at h; exact hlL h.1.symm
      simp [this, hL, Ne.symm hlL]
    obtain ⟨hrun, hfin⟩ := reset_run L ls τ3 hnd.2 (fun l' h => hlt l' (by simp [h]))
      (fun l' hl' s => by
        rw [hτ3]
        have : ¬ ∃ s', (sw l' s : AV B N) = sw l s' := fun ⟨s', h⟩ => by
          simp only [Sum.inr.injEq, Prod.mk.injEq] at h; exact hnd.1 (h.1 ▸ hl')
        have hne : l' ≠ l := fun h => hnd.1 (h ▸ hl')
        simp [this, hne, htrue l' (by simp [hl']) s]) hP3 hL3
    refine ⟨?_, ?_⟩
    · simp only [List.flatMap_cons, tri, List.cons_append, List.nil_append]
      exact ⟨s1, s2, s3, hrun⟩
    · intro x
      simp only [List.flatMap_cons, tri, List.cons_append, List.nil_append, final_cons]
      rw [hfin, hτ3]
      by_cases h1 : ∃ s, x = sw l s
      · simp [h1]
      · by_cases h2 : ∃ l' ∈ ls, ∃ s, x = sw l' s
        · simp only [h2, ite_true]
          symm; rw [if_pos]; obtain ⟨l', hl', s, rfl⟩ := h2; exact ⟨l', by simp [hl'], s, rfl⟩
        · simp only [h2, h1, ite_false]
          symm; rw [if_neg]
          rintro ⟨l', hl', s, rfl⟩
          simp only [List.mem_cons] at hl'
          rcases hl' with rfl | hl'
          · exact h1 ⟨s, rfl⟩
          · exact h2 ⟨l', hl', s, rfl⟩

/-- **Lower-bound construction.** From the base at `t`, levels `< i` in `P_0` and levels `≥ i`
off, there is a run of length `≥ 2^i L_t(S)` that leaves levels `≥ i` alone and ends with all
levels `< i` in `P_3`. -/
lemma exists_run_ge (hR : Bounded R) :
    ∀ i ≤ N, ∀ σ : Spin (AV B N), BaseAtT σ → (∀ l : Fin N, l.val < i → ∀ s, σ (sw l s) = false) →
      (∀ k : Fin N, i ≤ k.val → xv σ k = 0) →
      ∃ vs, IsRun (sys R N) σ vs ∧ 2 ^ i * lamFrom R tB ≤ vs.length ∧
        (∀ l : Fin N, l.val < i → ∀ s, final σ vs (sw l s) = true) ∧
        (∀ k : Fin N, i ≤ k.val → ∀ s, final σ vs (sw k s) = σ (sw k s))
  | 0, _, σ, hb, _, hoff => by
    obtain ⟨l, hr, hl⟩ := exists_run_length_eq_lamFrom hR tB
    have hbase : baseOf σ = tB := funext fun j => hb j
    refine ⟨l.map bv, isRun_base_of_allOff σ l (fun k => hoff k (Nat.zero_le _))
      (hbase ▸ hr), by simp [hl], fun l h => absurd h (Nat.not_lt_zero _), ?_⟩
    intro k _ s
    exact final_of_not_mem _ _ (by simp)
  | i + 1, hi, σ, hb, hlow, hoff => by
    let L : Fin N := ⟨i, by omega⟩
    -- first copy
    obtain ⟨r1, hr1, hl1, hfin1, hkeep1⟩ := exists_run_ge hR i (by omega) σ hb
      (fun l hl s => hlow l (by omega) s)
      (fun k hk => by
        rcases Nat.lt_or_ge i k.val with h | h
        · exact hoff k h
        · have : k = L := Fin.ext (by simp [L]; omega)
          subst this
          exact xv_eq_zero_of_off fun s => hlow _ (by simp [L]) s)
    set σ1 := final σ r1 with hσ1
    have hL1 : ∀ s, σ1 (sw L s) = false := fun s => by
      rw [hkeep1 L (by simp [L]) s]; exact hlow L (by simp [L]) s
    have hhigh1 : ∀ k : Fin N, i + 1 ≤ k.val → ∀ s, σ1 (sw k s) = σ (sw k s) := fun k hk s =>
      hkeep1 k (by omega) s
    have hxhigh1 : ∀ k : Fin N, L < k → xv σ1 k = 0 := fun k hk => by
      have : xv σ1 k = xv σ k := by simp [xv, hhigh1 k (by simp [Fin.lt_def, L] at hk; omega)]
      rw [this]; exact hoff k (by simp [Fin.lt_def, L] at hk; omega)
    have hXL1 : Xab σ1 L = 0 := Finset.sum_eq_zero fun k _ => by
      split_ifs with hk; exacts [hxhigh1 k hk, rfl]
    have hP1all : ∀ k, Proper σ1 k := by
      intro k
      rcases lt_trichotomy k L with h | rfl | h
      · unfold Proper; simp [hfin1 k (by simpa [Fin.lt_def, L] using h)]
      · unfold Proper; simp [hL1]
      · exact proper_of_xv_zero (hxhigh1 k h)
    -- `U_1`
    have sU1 : sys R N σ1 (sw L .a) := by
      rw [sys_sw_iff]; simp [pref, hL1, hXL1]
    set σ2 := flip σ1 (sw L .a) with hσ2
    have hP2all : ∀ k, Proper σ2 k := fun k => proper_flip sU1 (hP1all k)
    have hL2 : IsP1 σ2 L := by
      refine ⟨by simp [σ2, hL1], ?_, ?_⟩
      · rw [hσ2, flip_sw_sw_of_ne σ1 (show (L, Sw.c) ≠ (L, Sw.a) by simp)]; exact hL1 _
      · rw [hσ2, flip_sw_sw_of_ne σ1 (show (L, Sw.d) ≠ (L, Sw.a) by simp)]; exact hL1 _
    -- reset the lower groups
    let ls : List (Fin N) := (List.finRange N).filter (· < L)
    have hls : ∀ l, l ∈ ls ↔ l < L := fun l => by simp [ls]
    obtain ⟨hrr, hfr⟩ := reset_run (R := R) L ls σ2 ((List.nodup_finRange N).filter _)
      (fun l h => (hls l).mp h)
      (fun l h s => by
        have hl := (hls l).mp h
        rw [hσ2, flip_sw_other_level σ1 (ne_of_lt hl)]
        exact hfin1 l (by simpa [Fin.lt_def, L] using hl) s)
      hP2all hL2
    set σ3 := final σ2 (ls.flatMap tri) with hσ3
    have hσ3sw : ∀ k s, σ3 (sw k s) = if k < L then false else σ2 (sw k s) := by
      intro k s
      rw [hσ3]; refine (hfr (sw k s)).trans ?_
      by_cases hk : k < L
      · simp only [hk, ite_true]; rw [if_pos]; exact ⟨k, (hls k).mpr hk, s, rfl⟩
      · simp only [hk, ite_false]; rw [if_neg]
        rintro ⟨l', hl', s', h⟩
        simp at h; obtain ⟨rfl, rfl⟩ := h; exact hk ((hls _).mp hl')
    have hσ3bv : ∀ j, σ3 (bv j) = σ2 (bv j) := by
      intro j; rw [hσ3]; refine (hfr (bv j)).trans ?_; simp
    have hP3all : ∀ k, Proper σ3 k := by
      intro k; unfold Proper; simp only [hσ3sw]
      split_ifs; · simp
      · exact hP2all k
    have hL3 : IsP1 σ3 L := by
      unfold IsP1; simp only [hσ3sw, lt_irrefl, ite_false]; exact hL2
    -- reset the base
    let bl : List (AV B N) := ((univ.filter fun j => σ3 (bv j) = true).toList).map bv
    have hbl_nd : bl.Nodup := (Finset.nodup_toList _).map (fun a b h => by simpa using h)
    have hpd3 : PushDown σ3 := pushDown_of_proper hP3all (i := L) (by rw [xv_of_P1 hL3]; norm_num)
    have hrb : IsRun (sys R N) σ3 bl := by
      apply isRun_of_independent _ hbl_nd
      intro v hv τ hτ hτv
      simp only [bl, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
        true_and] at hv
      obtain ⟨j, hj, rfl⟩ := hv
      have hsame : ∀ k s, τ (sw k s) = σ3 (sw k s) := fun k s => hτ _ (by simp [bl])
      have hpd : PushDown τ := by
        obtain ⟨k, hk, ha⟩ := hpd3
        refine ⟨k, ?_, fun l hl => ?_⟩
        · simpa [xv, hsame] using hk
        · simpa [xv, hsame] using ha l hl
      rw [sys_bv_of_pushDown hpd, hτv]; exact hj
    set σ4 := final σ3 bl with hσ4def
    have hσ4 := final_of_nodup σ3 bl hbl_nd
    rw [← hσ4def] at hσ4
    have hσ4sw : ∀ k s, σ4 (sw k s) = σ3 (sw k s) := fun k s => by
      rw [hσ4]; simp [bl]
    have hb4 : BaseAtT σ4 := by
      intro j; rw [hσ4]
      by_cases hj : σ3 (bv j) = true
      · simp [bl, hj]
      · have : σ3 (bv j) = false := by simpa using hj
        simp [bl, this]
    have hlow4 : ∀ l < L, ∀ s, σ4 (sw l s) = false := fun l hl s => by
      rw [hσ4sw, hσ3sw]; simp [hl]
    have hL4 : IsP1 σ4 L := by unfold IsP1; simp only [hσ4sw]; exact hL3
    have hXL4 : Xab σ4 L = 0 := by
      have : Xab σ4 L = Xab σ1 L := by
        unfold Xab; refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs with hk
        · simp only [xv, hσ4sw, hσ3sw, not_lt.mpr hk.le, ite_false, hσ2,
            flip_sw_other_level σ1 (ne_of_gt hk)]
        · rfl
      rw [this, hXL1]
    -- `U_2`, `U_3`
    have sU2 : sys R N σ4 (sw L .c) := by
      rw [sys_sw_iff]
      simp only [pref, hL4.2.1, hL4.2.2, hL4.1, Bool.false_eq_true, false_iff, not_not, false_or,
        true_and]
      exact ⟨hXL4.le, hb4, hlow4⟩
    set σ5 := flip σ4 (sw L .c) with hσ5
    have sU3 : sys R N σ5 (sw L .d) := by
      have e1 : σ5 (sw L .d) = false := by
        rw [hσ5, flip_sw_sw_of_ne σ4 (show (L, Sw.d) ≠ (L, Sw.c) by simp)]; exact hL4.2.2
      have e2 : σ5 (sw L .c) = true := by rw [hσ5]; simp [hL4.2.1]
      have e3 : Xab σ5 L = 0 := by rw [hσ5, Xab_flip_sw_of_le σ4 le_rfl]; exact hXL4
      rw [sys_sw_iff]
      simp only [pref, e1, e2, e3, Bool.false_eq_true, false_iff, not_not, true_and, le_refl]
    set σ6 := flip σ5 (sw L .d) with hσ6
    have hσ6sw : ∀ k s, k ≠ L → σ6 (sw k s) = σ4 (sw k s) := fun k s hk => by
      rw [hσ6, flip_sw_other_level _ hk, hσ5, flip_sw_other_level _ hk]
    have hL6 : ∀ s, σ6 (sw L s) = true := by
      intro s; cases s
      · rw [hσ6, flip_sw_sw_of_ne _ (by simp), hσ5, flip_sw_sw_of_ne _ (by simp)]; exact hL4.1
      · rw [hσ6, flip_sw_sw_of_ne _ (by simp), hσ5]; simp [hL4.2.1]
      · rw [hσ6]; simp [σ5, flip_sw_sw_of_ne σ4 (show (L, Sw.d) ≠ (L, Sw.c) by simp), hL4.2.2]
    have hb6 : BaseAtT σ6 := by
      intro j; simp only [hσ6, hσ5, flip_sw_bv]; exact hb4 j
    have hhigh6 : ∀ k : Fin N, i + 1 ≤ k.val → ∀ s, σ6 (sw k s) = σ (sw k s) := by
      intro k hk s
      have hkL : L < k := by simp [Fin.lt_def, L]; omega
      rw [hσ6sw k s (ne_of_gt hkL), hσ4sw, hσ3sw, if_neg (not_lt.mpr hkL.le), hσ2,
        flip_sw_other_level σ1 (ne_of_gt hkL), hhigh1 k hk]
    -- second copy
    obtain ⟨r2, hr2, hl2, hfin2, hkeep2⟩ := exists_run_ge hR i (by omega) σ6 hb6
      (fun l hl s => by
        have hlL : l < L := by simp [Fin.lt_def, L]; omega
        rw [hσ6sw l s (ne_of_lt hlL)]; exact hlow4 l hlL s)
      (fun k hk => by
        rcases Nat.lt_or_ge i k.val with h | h
        · have : xv σ6 k = xv σ k := by simp [xv, hhigh6 k h]
          rw [this]; exact hoff k h
        · have : k = L := Fin.ext (by simp [L]; omega)
          subst this
          simp [xv, hL6, xf])
    refine ⟨r1 ++ [sw L .a] ++ ls.flatMap tri ++ bl ++ [sw L .c, sw L .d] ++ r2, ?_, ?_, ?_, ?_⟩
    · simp only [isRun_append, final_append, isRun_cons, isRun_nil, final_cons, final_nil,
        and_true]
      exact ⟨⟨⟨⟨⟨hr1, sU1⟩, hrr⟩, hrb⟩, sU2, sU3⟩, hr2⟩
    · simp only [List.length_append, List.length_cons, List.length_nil]
      rw [pow_succ]; nlinarith
    · intro l hl s
      have e : final σ (r1 ++ [sw L .a] ++ ls.flatMap tri ++ bl ++ [sw L .c, sw L .d] ++ r2) =
          final σ6 r2 := by simp [final_append, σ6, σ5, σ4, σ3, σ2, σ1]
      rw [e]
      rcases Nat.lt_or_ge l.val i with h | h
      · exact hfin2 l h s
      · have : l = L := Fin.ext (by simp [L]; omega)
        subst this
        rw [hkeep2 _ (by simp [L]) s]; exact hL6 s
    · intro k hk s
      have e : final σ (r1 ++ [sw L .a] ++ ls.flatMap tri ++ bl ++ [sw L .c, sw L .d] ++ r2) =
          final σ6 r2 := by simp [final_append, σ6, σ5, σ4, σ3, σ2, σ1]
      rw [e, hkeep2 k (by omega) s]; exact hhigh6 k hk s

/-- **Theorem A, lower bound (rule system).** `2^N L_t(S) ≤ Λ_any(A(N;S))`. -/
theorem lam_ge_rules (hR : Bounded R) : 2 ^ N * lamFrom R tB ≤ lam (sys R N) := by
  obtain ⟨vs, hr, hl, -, -⟩ := exists_run_ge hR N le_rfl (fun _ => false) (fun _ => rfl)
    (fun _ _ _ => rfl) (fun k hk => absurd k.isLt (not_lt.mpr hk))
  exact hl.trans (length_le_lam (bounded_rules hR) hr)

/-- **Theorem A (rule system).** -/
theorem theoremA_rules (hR : Bounded R) :
    2 ^ N * lamFrom R tB ≤ lam (sys R N) ∧
      lam (sys R N) ≤ 7 ^ N * (Fintype.card B + 1) + 2 ^ N * (lamFrom R tB + Fintype.card B) +
        lam R :=
  ⟨lam_ge_rules hR, lam_le_rules hR⟩

end FlipNCP.Hardness.Amp
