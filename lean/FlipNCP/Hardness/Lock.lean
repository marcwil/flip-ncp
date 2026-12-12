import FlipNCP.Hardness.Model

/-!
# The lock (paper: `lem:lock` (a) and (b))

The lock `S` couples a base field instance `Bf` on `VB` to a counter field instance `D` on
`VD` through one extra vertex `a*` (`ast`). With `λ_j = 1 + |h^D_j| + ∑_u |J^D_{uj}|`
(for a Max-Cut counter: one plus the total weight of `j`), a coupling vector `c : VB → ℤ`
and an offset `κ`:
`J_{a* j} = λ_j`, `h_j = h^D_j - λ_j` (`j ∈ VD`), `h_{a*} = ∑_j λ_j + κ`, `J_{a* u} = c_u`.

Local fields (`lock_phi_*`): `φ_j = φ^D_j + λ_j(σ_{a*} - 1)`, so `D` is *locked* at `-1`
while `a* = -1` and runs as `D` while `a* = +1`; `φ_{a*} = ∑_j λ_j(σ_j+1) + κ + ∑_u c_uσ_u`;
`φ_u = φ^B_u + c_u σ_{a*}`.

**Theorem B** uses `Bf = 3B`, `c = 𝟙_v`, `κ = 0`, all designated states gauged to `-1`
(all `false`, `t0`):
1. `lockB_noflip`: if no improving run of `B` from `t0` flips `v`, then every run of `S`
   from `t0` is a run of `B` from `t0`, so `L_t(S) ≤ L_t(B)`; with `lamFrom_lt_two_pow`,
   `L_t(S) < 2^{|B|}`.
2. `lockB_flip`: if some improving run of `B` from `t0` flips `v`, then
   `L_t(D) + 2 ≤ L_t(S)`. With Lemma 8 (`L_t(D(N',1)) ≥ 2^{N'}`, `lemmaEightLower`) this is
   the paper's `L_t(S) ≥ 2^{N'}`.

Part 3 (`Λ_any(S) ≤ 5·2^{|B|} + 2Λ_any(D) + |D| + 1`) is `lock_lam_le` in
`FlipNCP/Hardness/LockAny.lean`. The Theorem D variant
(`c ≡ 1`, `κ = n₀ - 2k + 1`) and the role of `λ_min ≥ k` are in
`FlipNCP/Hardness/IndepSet.lean`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace FlipNCP.Hardness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The all-`false` state (designated states are gauged to `-1`). -/
def t0 : Spin V := fun _ => false

/-! ### Runs of a field instance visit distinct states -/

lemma isRun_take {R : FlipSys V} {σ : Spin V} {vs : List V} (h : IsRun R σ vs) (i : ℕ) :
    IsRun R σ (vs.take i) := by
  rw [← List.take_append_drop i vs, isRun_append] at h; exact h.1

lemma energy2_take_lt (S : Field V) (hS : S.Wf) {σ : Spin V} {vs : List V}
    (h : IsRun S.sys σ vs) {i i' : ℕ} (hii : i < i') (hi' : i' ≤ vs.length) :
    S.energy2 (final σ (vs.take i)) < S.energy2 (final σ (vs.take i')) := by
  obtain ⟨d, rfl⟩ : ∃ d, i' = i + (d + 1) := ⟨i' - i - 1, by omega⟩
  rw [List.take_add, final_append]
  have hr : IsRun S.sys σ (vs.take i ++ (vs.drop i).take (d + 1)) := by
    rw [← List.take_add]; exact isRun_take h _
  rw [isRun_append] at hr
  have := Field.energy2_final S hS hr.2
  have hl : ((vs.drop i).take (d + 1)).length = d + 1 := by simp; omega
  rw [hl] at this; push_cast at this; linarith

/-- A run of a well-formed field instance never repeats a state, so it has fewer than
`2^{|V|}` flips. -/
lemma length_lt_two_pow (S : Field V) (hS : S.Wf) {σ : Spin V} {vs : List V}
    (h : IsRun S.sys σ vs) : vs.length < 2 ^ Fintype.card V := by
  let f : Fin (vs.length + 1) → Spin V := fun i => final σ (vs.take i)
  have hf : Function.Injective f := by
    intro i i' he
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hl | hl
    · have := energy2_take_lt S hS h hl (by omega); simp only [f] at he; rw [he] at this
      exact lt_irrefl _ this
    · have := energy2_take_lt S hS h hl (by omega); simp only [f] at he; rw [he] at this
      exact lt_irrefl _ this
  have := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at this
  omega

lemma lamFrom_lt_two_pow (S : Field V) (hS : S.Wf) (t : Spin V) :
    lamFrom S.sys t < 2 ^ Fintype.card V := by
  obtain ⟨vs, hvs, hl⟩ := exists_run_length_eq_lamFrom (S.bounded hS) t
  rw [← hl]; exact length_lt_two_pow S hS hvs

/-! ### The lock -/

namespace Lock

variable {VB VD : Type*} [Fintype VB] [DecidableEq VB] [Fintype VD] [DecidableEq VD]

/-- Vertices of the lock: `VB`, then `a* = none`, then `VD`. -/
abbrev LV (VB VD : Type*) := VB ⊕ Option VD
/-- A base vertex. -/
abbrev bu (u : VB) : LV VB VD := Sum.inl u
/-- The vertex `a*`. -/
abbrev ast : LV VB VD := Sum.inr none
/-- A counter vertex. -/
abbrev dv (j : VD) : LV VB VD := Sum.inr (some j)

/-- `λ_j = 1 + |h_j| + ∑_u |J_{uj}|`. -/
def lamD (D : Field VD) (j : VD) : ℤ := 1 + |D.h j| + ∑ u, |D.J u j|

/-- The lock instance. -/
def lock (Bf : Field VB) (D : Field VD) (c : VB → ℤ) (κ : ℤ) : Field (LV VB VD) where
  J x y := match x, y with
    | Sum.inl u, Sum.inl u' => Bf.J u u'
    | Sum.inl u, Sum.inr none => c u
    | Sum.inr none, Sum.inl u => c u
    | Sum.inr none, Sum.inr (some j) => lamD D j
    | Sum.inr (some j), Sum.inr none => lamD D j
    | Sum.inr (some j), Sum.inr (some j') => D.J j j'
    | _, _ => 0
  h x := match x with
    | Sum.inl u => Bf.h u
    | Sum.inr none => (∑ j, lamD D j) + κ
    | Sum.inr (some j) => D.h j - lamD D j

/-- The base part of a state. -/
def bpart (σ : Spin (LV VB VD)) : Spin VB := fun u => σ (bu u)
/-- The counter part of a state. -/
def dpart (σ : Spin (LV VB VD)) : Spin VD := fun j => σ (dv j)

variable (Bf : Field VB) (D : Field VD) (c : VB → ℤ) (κ : ℤ)

lemma lock_wf (hB : Bf.Wf) (hD : D.Wf) : (lock Bf D c κ).Wf := by
  constructor
  · rintro (u | _ | j) (u' | _ | j') <;> simp [lock, hB.1, hD.1]
  · rintro (u | _ | j) <;> simp [lock, hB.2, hD.2]

lemma lock_phi_bu (σ : Spin (LV VB VD)) (u : VB) :
    (lock Bf D c κ).phi σ (bu u) = Bf.phi (bpart σ) u + c u * sgn (σ ast) := by
  unfold Field.phi
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  simp [lock, bpart]; ring

lemma lock_phi_ast (σ : Spin (LV VB VD)) :
    (lock Bf D c κ).phi σ ast = (∑ j, lamD D j) + κ + (∑ u, c u * sgn (σ (bu u))) +
      ∑ j, lamD D j * sgn (σ (dv j)) := by
  unfold Field.phi
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  simp [lock]; ring

lemma lock_phi_dv (σ : Spin (LV VB VD)) (j : VD) :
    (lock Bf D c κ).phi σ (dv j) = D.phi (dpart σ) j - lamD D j + lamD D j * sgn (σ ast) := by
  unfold Field.phi
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  simp [lock, dpart]; ring

lemma abs_phi_lt_lamD (τ : Spin VD) (j : VD) : |D.phi τ j| < lamD D j := by
  unfold Field.phi lamD
  have : |D.h j + ∑ u, D.J u j * sgn (τ u)| ≤ |D.h j| + ∑ u, |D.J u j| :=
    (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun u _ => by rw [abs_mul, abs_sgn, mul_one])))
  linarith

/-- While `a* = -1`, the counter is locked: a counter vertex may flip iff it is `+1`. -/
lemma lock_dv_locked {σ : Spin (LV VB VD)} (ha : σ ast = false) (j : VD) :
    (lock Bf D c κ).sys σ (dv j) ↔ σ (dv j) = true := by
  unfold Field.sys
  rw [lock_phi_dv, ha, sgn_false]
  have := abs_lt.mp (abs_phi_lt_lamD D (dpart σ) j)
  cases σ (dv j) <;> simp <;> linarith

/-- While `a* = +1`, the counter runs as `D`. -/
lemma lock_dv_free {σ : Spin (LV VB VD)} (ha : σ ast = true) (j : VD) :
    (lock Bf D c κ).sys σ (dv j) ↔ D.sys (dpart σ) j := by
  unfold Field.sys
  rw [lock_phi_dv, ha, sgn_true]; simp [dpart]

lemma dpart_flip_dv (σ : Spin (LV VB VD)) (j : VD) : dpart (flip σ (dv j)) = flip (dpart σ) j := by
  funext j'; simp only [dpart, flip_apply]; by_cases h : j' = j <;> simp [h]

lemma bpart_flip_bu (σ : Spin (LV VB VD)) (u : VB) : bpart (flip σ (bu u)) = flip (bpart σ) u := by
  funext u'; simp only [bpart, flip_apply]; by_cases h : u' = u <;> simp [h]

lemma dpart_flip_ast (σ : Spin (LV VB VD)) : dpart (flip σ ast) = dpart σ := by
  funext j; simp [dpart, flip_apply]

lemma bpart_flip_ast (σ : Spin (LV VB VD)) : bpart (flip σ ast) = bpart σ := by
  funext j; simp [bpart, flip_apply]

lemma bpart_final_map (σ : Spin (LV VB VD)) (ws : List VB) :
    bpart (final σ (ws.map bu)) = final (bpart σ) ws := by
  induction ws generalizing σ with
  | nil => rfl
  | cons u ws ih => simp only [List.map_cons, final_cons, ih, bpart_flip_bu]

lemma final_map_dv (σ : Spin (LV VB VD)) (ws : List VD) :
    dpart (final σ (ws.map dv)) = final (dpart σ) ws := by
  induction ws generalizing σ with
  | nil => rfl
  | cons u ws ih => simp only [List.map_cons, final_cons, ih, dpart_flip_dv]

/-- Runs of `D` lift to the lock while `a* = +1`. -/
lemma lift_D : ∀ (ws : List VD) {σ : Spin (LV VB VD)}, σ ast = true →
    IsRun D.sys (dpart σ) ws → IsRun (lock Bf D c κ).sys σ (ws.map dv)
  | [], _, _, _ => trivial
  | j :: ws, σ, ha, h => by
    refine ⟨(lock_dv_free Bf D c κ ha j).2 h.1, ?_⟩
    refine lift_D ws (by rw [flip_of_ne σ (by simp)]; exact ha) ?_
    rw [dpart_flip_dv]; exact h.2

end Lock

/-! ### Theorem B -/

namespace Lock

variable {VB VD : Type*} [Fintype VB] [DecidableEq VB] [Fintype VD] [DecidableEq VD]
variable (B : Field VB) (D : Field VD) (v : VB)

/-- `3B`. -/
def scale3 : Field VB := ⟨fun u u' => 3 * B.J u u', fun u => 3 * B.h u⟩

lemma scale3_phi (τ : Spin VB) (u : VB) : (scale3 B).phi τ u = 3 * B.phi τ u := by
  simp [Field.phi, scale3, mul_add, Finset.mul_sum, mul_assoc]

lemma scale3_wf (hB : B.Wf) : (scale3 B).Wf :=
  ⟨fun u u' => by simp [scale3, hB.1 u u'], fun u => by simp [scale3, hB.2 u]⟩

/-- The lock of Theorem B. -/
def lockB : Field (LV VB VD) := lock (scale3 B) D (fun u => if u = v then 1 else 0) 0

variable {B D v}

lemma lockB_bu_ne {σ : Spin (LV VB VD)} {u : VB} (hu : u ≠ v) :
    (lockB B D v).sys σ (bu u) ↔ B.sys (bpart σ) u := by
  unfold Field.sys lockB
  rw [lock_phi_bu, scale3_phi]; simp only [hu, ite_false, zero_mul, add_zero]
  show sgn (σ (bu u)) * _ < 0 ↔ sgn (σ (bu u)) * _ < 0
  rcases sgn_eq_or (σ (bu u)) with hs | hs <;> rw [hs] <;> constructor <;> intro h <;> linarith

lemma lockB_bv {σ : Spin (LV VB VD)} (hv : σ (bu v) = false) (ha : σ ast = false) :
    (lockB B D v).sys σ (bu v) ↔ B.sys (bpart σ) v := by
  unfold Field.sys lockB
  rw [lock_phi_bu, scale3_phi]
  simp only [ite_true, ha, hv, sgn_false, bpart]
  omega

lemma lockB_ast {σ : Spin (LV VB VD)} (hd : ∀ j, σ (dv j) = false) (ha : σ ast = false) :
    (lockB B D v).sys σ ast ↔ σ (bu v) = true := by
  unfold Field.sys lockB
  rw [lock_phi_ast]
  simp only [hd, ha, sgn_false, mul_neg, mul_one, Finset.sum_neg_distrib, add_zero]
  rw [Finset.sum_eq_single v (fun u _ hu => by simp [hu]) (by simp)]
  cases σ (bu v) <;> simp

/-- The invariant of a run of the lock from `t0` while `v` has not flipped. -/
lemma lockB_noflip_aux (hno : ∀ ws, IsRun B.sys t0 ws → v ∉ ws) :
    ∀ (vs : List (LV VB VD)) (σ : Spin (LV VB VD)) (pre : List VB), σ ast = false →
      (∀ j, σ (dv j) = false) → σ (bu v) = false → IsRun B.sys t0 pre →
      final t0 pre = bpart σ → IsRun (lockB B D v).sys σ vs →
      ∃ ws, IsRun B.sys (bpart σ) ws ∧ ws.length = vs.length
  | [], _, _, _, _, _, _, _, _ => ⟨[], trivial, rfl⟩
  | x :: vs, σ, pre, ha, hd, hv, hpre, hfin, h => by
    obtain ⟨hx, hrest⟩ := h
    rcases x with u | _ | j
    · by_cases hu : u = v
      · subst hu
        have hB := (lockB_bv hv ha).1 hx
        refine absurd (hno (pre ++ [u]) ?_) (by simp)
        rw [isRun_append, hfin]; exact ⟨hpre, hB, trivial⟩
      · have hB := (lockB_bu_ne hu).1 hx
        obtain ⟨ws, hws, hl⟩ := lockB_noflip_aux hno vs (flip σ (bu u)) (pre ++ [u])
          (by rw [flip_of_ne σ (by simp)]; exact ha)
          (fun j => by rw [flip_of_ne σ (by simp)]; exact hd j)
          (by rw [flip_of_ne σ (by simpa using Ne.symm hu)]; exact hv)
          (by rw [isRun_append, hfin]; exact ⟨hpre, hB, trivial⟩)
          (by rw [final_append, hfin, bpart_flip_bu]; rfl) hrest
        refine ⟨u :: ws, ⟨hB, by rw [← bpart_flip_bu]; exact hws⟩, by simp [hl]⟩
    · have := (lockB_ast hd ha).1 hx; rw [hv] at this; exact absurd this (by simp)
    · have := (lock_dv_locked _ D _ _ ha j).1 hx; rw [hd j] at this; exact absurd this (by simp)

/-- **Theorem B.1.** If no improving run of `B` from `t0` flips `v`, then every run of the
lock from `t0` is no longer than a run of `B` from `t0`. -/
theorem lockB_noflip (hB : B.Wf) (hno : ∀ ws, IsRun B.sys t0 ws → v ∉ ws) :
    lamFrom (lockB B D v).sys t0 ≤ lamFrom B.sys t0 := by
  refine lamFrom_le _ _ fun vs hvs => ?_
  obtain ⟨ws, hws, hl⟩ := lockB_noflip_aux hno vs t0 [] rfl (fun _ => rfl) rfl trivial rfl hvs
  rw [← hl]; exact length_le_lamFrom (B.bounded hB) hws

/-- **Theorem B.1**, with the bound `2^{|B|}` of the paper. -/
theorem lockB_noflip_two_pow (hB : B.Wf) (hno : ∀ ws, IsRun B.sys t0 ws → v ∉ ws) :
    lamFrom (lockB B D v).sys t0 < 2 ^ Fintype.card VB :=
  (lockB_noflip hB hno).trans_lt (lamFrom_lt_two_pow B hB t0)

lemma exists_first {α : Type*} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → ∃ pre post, l = pre ++ a :: post ∧ a ∉ pre
  | b :: l, h => by
    by_cases hb : b = a
    · exact ⟨[], l, by simp [hb], by simp⟩
    · have : a ∈ l := by simpa [Ne.symm hb] using h
      obtain ⟨pre, post, rfl, hn⟩ := exists_first this
      exact ⟨b :: pre, post, rfl, by simp [Ne.symm hb, hn]⟩

/-- Runs of `B` avoiding `v` lift to the lock while `a*`, `v` and the counter are `-1`. -/
lemma lift_pre : ∀ (pre : List VB) {σ : Spin (LV VB VD)}, σ ast = false →
    (∀ j, σ (dv j) = false) → σ (bu v) = false → v ∉ pre →
    IsRun B.sys (bpart σ) pre → IsRun (lockB B D v).sys σ (pre.map bu)
  | [], _, _, _, _, _, _ => trivial
  | u :: pre, σ, ha, hd, hv, hn, h => by
    have hu : u ≠ v := fun e => hn (by simp [e])
    refine ⟨(lockB_bu_ne hu).2 h.1, lift_pre pre ?_ ?_ ?_ (fun e => hn (by simp [e])) ?_⟩
    · rw [flip_of_ne σ (by simp)]; exact ha
    · exact fun j => by rw [flip_of_ne σ (by simp)]; exact hd j
    · rw [flip_of_ne σ (by simpa using Ne.symm hu)]; exact hv
    · rw [bpart_flip_bu]; exact h.2

/-- **Theorem B.2.** If some improving run of `B` from `t0` flips `v`, then the lock has a
run from `t0` longer than every run of `D` from `t0`: `L_t(D) + 2 ≤ L_t(S)`. -/
theorem lockB_flip (hB : B.Wf) (hD : D.Wf) (hyes : ∃ ws, IsRun B.sys t0 ws ∧ v ∈ ws) :
    lamFrom D.sys t0 + 2 ≤ lamFrom (lockB B D v).sys t0 := by
  obtain ⟨ws, hws, hv⟩ := hyes
  obtain ⟨pre, post, rfl, hn⟩ := exists_first hv
  rw [isRun_append] at hws
  obtain ⟨hpre, hvB, -⟩ := hws
  obtain ⟨wd, hwd, hl⟩ := exists_run_length_eq_lamFrom (D.bounded hD) t0
  let σ1 := final (t0 : Spin (LV VB VD)) (pre.map bu)
  have hnm : ∀ x, x ∉ pre.map (bu (VD := VD)) → σ1 x = false :=
    fun x hx => final_of_not_mem _ _ hx
  have h1a : σ1 ast = false := hnm _ (by simp)
  have h1d : ∀ j, σ1 (dv j) = false := fun j => hnm _ (by simp)
  have h1v : σ1 (bu v) = false := hnm _ (by simpa using hn)
  have h1b : bpart σ1 = final t0 pre := bpart_final_map _ _
  let σ2 := flip σ1 (bu v)
  let σ3 := flip σ2 ast
  have hrun : IsRun (lockB B D v).sys t0 (pre.map bu ++ [bu v, ast] ++ wd.map dv) := by
    rw [isRun_append, isRun_append]
    refine ⟨⟨lift_pre pre rfl (fun _ => rfl) rfl hn hpre, ?_⟩, ?_⟩
    · refine ⟨(lockB_bv h1v h1a).2 (by rw [h1b]; exact hvB), (lockB_ast ?_ ?_).2 ?_, trivial⟩
      · exact fun j => by rw [flip_of_ne σ1 (by simp)]; exact h1d j
      · rw [flip_of_ne σ1 (by simp)]; exact h1a
      · simp only [flip_apply, ite_true]; rw [show final t0 (pre.map bu) (bu v) = σ1 (bu v) from rfl, h1v]; rfl
    · rw [final_append]
      show IsRun _ σ3 _
      refine lift_D _ D _ _ wd (by simp [σ3, flip_apply, σ2, h1a]) ?_
      have : dpart σ3 = t0 := by
        funext j; simp [σ3, σ2, dpart, flip_apply, h1d j]; rfl
      rw [this]; exact hwd
  have := length_le_lamFrom ((lockB B D v).bounded
    (lock_wf _ _ _ _ (scale3_wf B hB) hD)) hrun
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at this
  omega

end Lock

end FlipNCP.Hardness
