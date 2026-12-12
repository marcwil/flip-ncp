import FlipNCP.Hardness.Lock

/-!
# The counter `D(N',1)` (paper: `lem:counter`)

One level of the counter adds four vertices `a, a', b, b'` (`Top`) to an instance `S` on `V`
(`ext S`). With `ρ_j = λ_j = 1 + |h_j| + ∑_u |J_{uj}|` (for Max-Cut: one plus the total
weight of `j` so far) and `R = ∑_j ρ_j`, the Max-Cut weights are
`w(a,j) = ρ_j`, `w(b,j) = -ρ_j`, `w(a,a') = w(b,b') = R+1`; in field form `J = -w`, `h = 0`
on the new vertices.

Local rules (`ext_sys_*`):
* `a` (resp. `a'`, `b`, `b'`) may flip iff it is aligned with its partner, so each pair flips
  at most once;
* an old vertex runs as in `S` while `σ_a = σ_b`, and prefers the value of `b` otherwise.

`ext_lower`: `2 L_t(S) + 2 ≤ L_t(ext S)`. `ext_upper`: `Λ(ext S) ≤ 2Λ(S) + 2|V| + 2`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace FlipNCP.Hardness.Counter

open Lock

/-- The four vertices of a new level. -/
inductive Top | a | a' | b | b'
  deriving DecidableEq

instance : Fintype Top := ⟨{.a, .a', .b, .b'}, by intro x; cases x <;> simp⟩

lemma sum_top {M : Type*} [AddCommMonoid M] (f : Top → M) :
    ∑ x, f x = f .a + f .a' + f .b + f .b' := by
  show ∑ x ∈ ({.a, .a', .b, .b'} : Finset Top), f x = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]; abel

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `R = ∑_j ρ_j`. -/
def RR (S : Field V) : ℤ := ∑ j, lamD S j

/-- One level of the counter. -/
def ext (S : Field V) : Field (V ⊕ Top) where
  J x y := match x, y with
    | .inl u, .inl u' => S.J u u'
    | .inl j, .inr .a => - lamD S j
    | .inr .a, .inl j => - lamD S j
    | .inl j, .inr .b => lamD S j
    | .inr .b, .inl j => lamD S j
    | .inr .a, .inr .a' => -(RR S + 1)
    | .inr .a', .inr .a => -(RR S + 1)
    | .inr .b, .inr .b' => -(RR S + 1)
    | .inr .b', .inr .b => -(RR S + 1)
    | _, _ => 0
  h x := match x with
    | .inl u => S.h u
    | .inr _ => 0

/-- The old part of a state. -/
def vp (σ : Spin (V ⊕ Top)) : Spin V := fun j => σ (.inl j)

variable (S : Field V)

lemma ext_wf (hS : S.Wf) : (ext S).Wf := by
  constructor
  · rintro (u | x) (u' | y)
    · exact hS.1 u u'
    · cases y <;> rfl
    · cases x <;> rfl
    · cases x <;> cases y <;> rfl
  · rintro (u | x)
    · exact hS.2 u
    · cases x <;> rfl

lemma lamD_nonneg (j : V) : 0 ≤ lamD S j := by
  unfold lamD
  have := Finset.sum_nonneg fun u (_ : u ∈ univ) => abs_nonneg (S.J u j)
  have := abs_nonneg (S.h j); linarith

lemma one_le_lamD (j : V) : 1 ≤ lamD S j := by
  unfold lamD
  have := Finset.sum_nonneg fun u (_ : u ∈ univ) => abs_nonneg (S.J u j)
  have := abs_nonneg (S.h j); linarith

lemma abs_sum_lam_le (τ : Spin V) : |∑ j, lamD S j * sgn (τ j)| ≤ RR S := by
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  unfold RR
  exact Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_sgn, mul_one,
    abs_of_nonneg (lamD_nonneg S j)]

lemma ext_phi_old (σ : Spin (V ⊕ Top)) (j : V) :
    (ext S).phi σ (.inl j) = S.phi (vp σ) j - lamD S j * sgn (σ (.inr .a)) +
      lamD S j * sgn (σ (.inr .b)) := by
  unfold Field.phi; rw [Fintype.sum_sum_type, sum_top]; simp [ext, vp]; ring

lemma ext_phi_a (σ : Spin (V ⊕ Top)) :
    (ext S).phi σ (.inr .a) = -(∑ j, lamD S j * sgn (σ (.inl j))) -
      (RR S + 1) * sgn (σ (.inr .a')) := by
  unfold Field.phi; rw [Fintype.sum_sum_type, sum_top]; simp [ext]; ring

lemma ext_phi_a' (σ : Spin (V ⊕ Top)) :
    (ext S).phi σ (.inr .a') = -(RR S + 1) * sgn (σ (.inr .a)) := by
  unfold Field.phi; rw [Fintype.sum_sum_type, sum_top]; simp [ext]

lemma ext_phi_b (σ : Spin (V ⊕ Top)) :
    (ext S).phi σ (.inr .b) = (∑ j, lamD S j * sgn (σ (.inl j))) -
      (RR S + 1) * sgn (σ (.inr .b')) := by
  unfold Field.phi; rw [Fintype.sum_sum_type, sum_top]; simp [ext]; ring

lemma ext_phi_b' (σ : Spin (V ⊕ Top)) :
    (ext S).phi σ (.inr .b') = -(RR S + 1) * sgn (σ (.inr .b)) := by
  unfold Field.phi; rw [Fintype.sum_sum_type, sum_top]; simp [ext]

/-- The partner of a top vertex. -/
def partner : Top → Top
  | .a => .a' | .a' => .a | .b => .b' | .b' => .b

/-- A top vertex may flip iff it is aligned with its partner. -/
lemma ext_sys_top (σ : Spin (V ⊕ Top)) (x : Top) :
    (ext S).sys σ (.inr x) ↔ σ (.inr x) = σ (.inr (partner x)) := by
  unfold Field.sys
  have hs := abs_le.mp (abs_sum_lam_le S (vp σ))
  have hR : 0 ≤ RR S := Finset.sum_nonneg fun j _ => lamD_nonneg S j
  simp only [vp] at hs
  cases x
  · rw [ext_phi_a]; simp only [partner]
    cases σ (.inr .a) <;> cases σ (.inr .a') <;> simp <;> nlinarith
  · rw [ext_phi_a']; simp only [partner]
    cases σ (.inr .a) <;> cases σ (.inr .a') <;> simp <;> nlinarith
  · rw [ext_phi_b]; simp only [partner]
    cases σ (.inr .b) <;> cases σ (.inr .b') <;> simp <;> nlinarith
  · rw [ext_phi_b']; simp only [partner]
    cases σ (.inr .b) <;> cases σ (.inr .b') <;> simp <;> nlinarith

/-- While `σ_a = σ_b`, the old part runs as `S`. -/
lemma ext_sys_old_eq {σ : Spin (V ⊕ Top)} (h : σ (.inr .a) = σ (.inr .b)) (j : V) :
    (ext S).sys σ (.inl j) ↔ S.sys (vp σ) j := by
  unfold Field.sys; rw [ext_phi_old, h]; simp [vp]

/-- While `σ_a ≠ σ_b`, an old vertex may flip iff it differs from `b`. -/
lemma ext_sys_old_ne {σ : Spin (V ⊕ Top)} (h : σ (.inr .a) ≠ σ (.inr .b)) (j : V) :
    (ext S).sys σ (.inl j) ↔ σ (.inl j) ≠ σ (.inr .b) := by
  unfold Field.sys; rw [ext_phi_old]
  have := abs_lt.mp (abs_phi_lt_lamD S (vp σ) j)
  revert h
  cases σ (.inr .a) <;> cases σ (.inr .b) <;> cases σ (.inl j) <;> simp <;> linarith

lemma vp_flip_old (σ : Spin (V ⊕ Top)) (j : V) : vp (flip σ (.inl j)) = flip (vp σ) j := by
  funext j'; simp only [vp, flip_apply]; by_cases h : j' = j <;> simp [h]

lemma vp_flip_top (σ : Spin (V ⊕ Top)) (x : Top) : vp (flip σ (.inr x)) = vp σ := by
  funext j; simp [vp, flip_apply]

/-- Runs of `S` lift while `σ_a = σ_b`. -/
lemma lift_S : ∀ (ws : List V) {σ : Spin (V ⊕ Top)}, σ (.inr .a) = σ (.inr .b) →
    IsRun S.sys (vp σ) ws → IsRun (ext S).sys σ (ws.map .inl)
  | [], _, _, _ => trivial
  | j :: ws, σ, he, h => by
    refine ⟨(ext_sys_old_eq S he j).2 h.1, lift_S ws ?_ ?_⟩
    · rw [flip_of_ne σ (by simp), flip_of_ne σ (by simp)]; exact he
    · rw [vp_flip_old]; exact h.2

/-- **Lemma 8, recursion for the lower bound**: `2 L_t(S) + 2 ≤ L_t(ext S)`. -/
theorem ext_lower (hS : S.Wf) : 2 * lamFrom S.sys t0 + 2 ≤ lamFrom (ext S).sys t0 := by
  obtain ⟨ws, hws, hl⟩ := exists_run_length_eq_lamFrom (S.bounded hS) t0
  let τ := final (t0 : Spin V) ws
  -- phase 1: run `S` from `t0`
  have h1 : IsRun (ext S).sys t0 (ws.map .inl) := lift_S S ws rfl hws
  let σ1 := final (t0 : Spin (V ⊕ Top)) (ws.map .inl)
  have hσ1top : ∀ x : Top, σ1 (.inr x) = false := fun x => final_of_not_mem _ _ (by simp)
  have hσ1v : vp σ1 = τ := by
    have : ∀ (ws : List V) (σ : Spin (V ⊕ Top)), vp (final σ (ws.map .inl)) = final (vp σ) ws := by
      intro ws; induction ws with
      | nil => intro σ; rfl
      | cons j ws ih => intro σ; simp only [List.map_cons, final_cons, ih, vp_flip_old]
    exact this ws t0
  -- phase 2: flip `a`
  let σ2 := flip σ1 (.inr .a)
  have h2 : (ext S).sys σ1 (.inr .a) := by
    rw [ext_sys_top]; simp [partner, hσ1top]
  -- phase 3: flip back the displaced old vertices
  let L := (univ.filter fun j => τ j = true).toList.map (Sum.inl (β := Top))
  have hLnd : L.Nodup := (Finset.nodup_toList _).map (fun _ _ h => Sum.inl_injective h)
  have hLmem : ∀ x, x ∈ L ↔ ∃ j, τ j = true ∧ x = .inl j := by
    intro x
    simp only [L, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  have hLtop : ∀ x : Top, (Sum.inr x : V ⊕ Top) ∉ L := by
    intro x hx; obtain ⟨j, _, e⟩ := (hLmem _).1 hx; cases e
  have hσ21 : ∀ j, σ2 (.inl j) = τ j := fun j => by
    rw [show σ2 (.inl j) = σ1 (.inl j) from flip_of_ne _ (by simp),
      show σ1 (.inl j) = vp σ1 j from rfl, hσ1v]
  have h3 : IsRun (ext S).sys σ2 L := by
    refine isRun_of_independent L hLnd σ2 fun x hx ρ hρ hρx => ?_
    obtain ⟨j, hj, rfl⟩ := (hLmem x).1 hx
    have ha : ρ (.inr .a) = true := by
      rw [hρ _ (hLtop _)]; simp [σ2, flip_apply, hσ1top]
    have hb : ρ (.inr .b) = false := by
      rw [hρ _ (hLtop _)]; simp [σ2, flip_apply, hσ1top]
    rw [ext_sys_old_ne S (by rw [ha, hb]; simp), hρx, hb, hσ21, hj]; simp
  let σ3 := final σ2 L
  have hσ3 := final_of_nodup σ2 L hLnd
  have hσ3v : vp σ3 = t0 := by
    funext j; show final σ2 L (.inl j) = false; rw [hσ3]
    by_cases hj : τ j = true
    · rw [if_pos ((hLmem _).2 ⟨j, hj, rfl⟩), hσ21, hj]; rfl
    · rw [if_neg (by rw [hLmem]; rintro ⟨j', hj', e⟩; cases e; exact hj hj'), hσ21]
      simpa using hj
  have hσ3top : ∀ x : Top, σ3 (.inr x) = σ2 (.inr x) := fun x => by
    show final σ2 L _ = _; rw [hσ3, if_neg (hLtop x)]
  -- phase 4: flip `b`
  have h4 : (ext S).sys σ3 (.inr .b) := by
    rw [ext_sys_top]; simp only [partner, hσ3top]; simp [σ2, flip_apply, hσ1top]
  let σ4 := flip σ3 (.inr .b)
  -- phase 5: run `S` from `t0` again
  have h5 : IsRun (ext S).sys σ4 (ws.map .inl) := by
    refine lift_S S ws ?_ ?_
    · simp [σ4, flip_apply, hσ3top, σ2, hσ1top]
    · rw [show vp σ4 = vp σ3 from vp_flip_top _ _, hσ3v]; exact hws
  have hrun : IsRun (ext S).sys t0 (ws.map .inl ++ [.inr .a] ++ L ++ [.inr .b] ++ ws.map .inl) := by
    simp only [isRun_append, final_append]
    exact ⟨⟨⟨⟨h1, h2, trivial⟩, h3⟩, h4, trivial⟩, h5⟩
  have := length_le_lamFrom ((ext S).bounded (ext_wf S hS)) hrun
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at this
  omega

/-! ### Upper bound -/

/-- Number of aligned top pairs (each top flip breaks one). -/
def kal (σ : Spin (V ⊕ Top)) : ℕ :=
  (if σ (.inr .a) = σ (.inr .a') then 1 else 0) + (if σ (.inr .b) = σ (.inr .b') then 1 else 0)

lemma kal_le_two (σ : Spin (V ⊕ Top)) : kal σ ≤ 2 := by unfold kal; split_ifs <;> omega

lemma kal_flip_old (σ : Spin (V ⊕ Top)) (j : V) : kal (flip σ (.inl j)) = kal σ := by
  simp [kal, flip_apply]

lemma kal_flip_top {σ : Spin (V ⊕ Top)} {x : Top} (h : (ext S).sys σ (.inr x)) :
    kal (flip σ (.inr x)) + 1 = kal σ := by
  rw [ext_sys_top] at h
  cases x <;> simp only [partner] at h <;> simp only [kal, flip_apply] <;>
    revert h <;> cases σ (.inr .a) <;> cases σ (.inr .a') <;> cases σ (.inr .b) <;>
      cases σ (.inr .b') <;> simp

/-- Old vertices that differ from `b`. -/
def cntU (σ : Spin (V ⊕ Top)) : ℕ := (univ.filter fun j => σ (.inl j) ≠ σ (.inr .b)).card

lemma cntU_le (σ : Spin (V ⊕ Top)) : cntU σ ≤ Fintype.card V := Finset.card_le_univ _

lemma cntU_flip_old {σ : Spin (V ⊕ Top)} {j : V} (h : σ (.inl j) ≠ σ (.inr .b)) :
    cntU (flip σ (.inl j)) + 1 = cntU σ := by
  unfold cntU
  rw [show (univ.filter fun j' => flip σ (.inl j) (.inl j') ≠ flip σ (.inl j) (.inr .b)) =
      (univ.filter fun j' => σ (.inl j') ≠ σ (.inr .b)).erase j by
    ext j'; by_cases e : j' = j
    · subst e; simp [flip_apply]; exact h
    · simp [flip_apply, e]]
  rw [Finset.card_erase_add_one (by simpa using h)]

lemma cntU_flip_top {σ : Spin (V ⊕ Top)} {x : Top} (hx : x ≠ .b) :
    cntU (flip σ (.inr x)) = cntU σ := by
  unfold cntU; congr 1; ext j; simp [flip_apply, Ne.symm hx]

/-- Bounds for the rest of a run after the current segment. -/
def XX (Λ n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 => (1 + max (XX Λ n k).1 (n + (XX Λ n k).2), 1 + max (XX Λ n k).2 (Λ + (XX Λ n k).1))

/-- The segment statement with at most `k` aligned top pairs. -/
def SegP (S : Field V) (k : ℕ) : Prop :=
  (∀ (vs : List (V ⊕ Top)) (σ : Spin (V ⊕ Top)), σ (.inr .a) = σ (.inr .b) → kal σ ≤ k →
    IsRun (ext S).sys σ vs → ∃ w, IsRun S.sys (vp σ) w ∧
      vs.length ≤ w.length + (XX (lam S.sys) (Fintype.card V) k).1) ∧
  (∀ (vs : List (V ⊕ Top)) (σ : Spin (V ⊕ Top)), σ (.inr .a) ≠ σ (.inr .b) → kal σ ≤ k →
    IsRun (ext S).sys σ vs → vs.length ≤ cntU σ + (XX (lam S.sys) (Fintype.card V) k).2)

lemma segP (hS : S.Wf) (k : ℕ) : SegP S k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  -- a top flip from a state with `kal ≤ k` lands in `kal ≤ k - 1`
  have htop : ∀ {σ : Spin (V ⊕ Top)} {x : Top}, (ext S).sys σ (.inr x) → kal σ ≤ k →
      ∃ k', k = k' + 1 ∧ kal (flip σ (.inr x)) ≤ k' := by
    intro σ x hx hk
    have := kal_flip_top S hx
    exact ⟨k - 1, by omega, by omega⟩
  set Λ := lam S.sys
  set n := Fintype.card V
  refine ⟨?_, ?_⟩
  · intro vs
    induction vs with
    | nil => intro σ _ _ _; exact ⟨[], trivial, by simp⟩
    | cons x vs ihv =>
      intro σ he hk h
      obtain ⟨hx, hrest⟩ := h
      rcases x with j | t
      · have hj := (ext_sys_old_eq S he j).1 hx
        obtain ⟨w, hw, hl⟩ := ihv (flip σ (.inl j))
          (by rw [flip_of_ne σ (by simp), flip_of_ne σ (by simp)]; exact he)
          (by rw [kal_flip_old]; exact hk) hrest
        refine ⟨j :: w, ⟨hj, by rw [← vp_flip_old]; exact hw⟩, by simp; omega⟩
      · obtain ⟨k', rfl, hk'⟩ := htop hx hk
        have ihk := ih k' (by omega)
        simp only [XX]
        cases t
        · have := ihk.2 vs _ (by simp [flip_apply]; rw [he]; try simp) hk' hrest
          have := cntU_le (flip σ (.inr .a))
          refine ⟨[], trivial, ?_⟩; simp; omega
        · obtain ⟨w, hw, hl⟩ := ihk.1 vs _ (by simp [flip_apply]; exact he) hk' hrest
          rw [vp_flip_top] at hw
          refine ⟨w, hw, ?_⟩; simp; omega
        · have := ihk.2 vs _ (by simp [flip_apply]; rw [he]; try simp) hk' hrest
          have := cntU_le (flip σ (.inr .b))
          refine ⟨[], trivial, ?_⟩; simp; omega
        · obtain ⟨w, hw, hl⟩ := ihk.1 vs _ (by simp [flip_apply]; exact he) hk' hrest
          rw [vp_flip_top] at hw
          refine ⟨w, hw, ?_⟩; simp; omega
  · intro vs
    induction vs with
    | nil => intro σ _ _ _; simp
    | cons x vs ihv =>
      intro σ he hk h
      obtain ⟨hx, hrest⟩ := h
      rcases x with j | t
      · have hj := (ext_sys_old_ne S he j).1 hx
        have := ihv (flip σ (.inl j))
          (by rw [flip_of_ne σ (by simp), flip_of_ne σ (by simp)]; exact he)
          (by rw [kal_flip_old]; exact hk) hrest
        have := cntU_flip_old hj
        simp; omega
      · obtain ⟨k', rfl, hk'⟩ := htop hx hk
        have ihk := ih k' (by omega)
        simp only [XX]
        cases t
        · obtain ⟨w, hw, hl⟩ := ihk.1 vs _ (by
            simp [flip_apply]; revert he; cases σ (.inr .a) <;> cases σ (.inr .b) <;> simp)
            hk' hrest
          have := length_le_lam (S.bounded hS) hw
          simp; omega
        · have := ihk.2 vs _ (by simp [flip_apply]; exact he) hk' hrest
          rw [cntU_flip_top (by decide)] at this
          simp; omega
        · obtain ⟨w, hw, hl⟩ := ihk.1 vs _ (by
            simp [flip_apply]; revert he; cases σ (.inr .a) <;> cases σ (.inr .b) <;> simp)
            hk' hrest
          have := length_le_lam (S.bounded hS) hw
          simp; omega
        · have := ihk.2 vs _ (by simp [flip_apply]; exact he) hk' hrest
          rw [cntU_flip_top (by decide)] at this
          simp; omega

/-- **Lemma 8, recursion for the upper bound**: `Λ(ext S) ≤ 2Λ(S) + 2|V| + 2`. -/
theorem ext_upper (hS : S.Wf) :
    lam (ext S).sys ≤ 2 * lam S.sys + 2 * Fintype.card V + 2 := by
  refine lam_le _ fun σ vs h => ?_
  obtain ⟨hE, hU⟩ := segP S hS 2
  simp only [XX] at hE hU
  by_cases he : σ (.inr .a) = σ (.inr .b)
  · obtain ⟨w, hw, hl⟩ := hE vs σ he (kal_le_two σ) h
    have := length_le_lam (S.bounded hS) hw
    omega
  · have := hU vs σ he (kal_le_two σ) h
    have := cntU_le σ
    omega

/-! ### The weights `λ` after one level -/

lemma lamD_ext_old (j : V) : lamD (ext S) (.inl j) = 3 * lamD S j := by
  unfold lamD
  rw [Fintype.sum_sum_type, sum_top]
  simp only [ext, abs_neg, abs_of_nonneg (lamD_nonneg S j)]
  unfold lamD; ring

lemma lamD_ext_top (x : Top) : RR S + 2 ≤ lamD (ext S) (.inr x) := by
  have hR : 0 ≤ RR S := Finset.sum_nonneg fun j _ => lamD_nonneg S j
  have hsum : ∑ j, |lamD S j| = RR S :=
    Finset.sum_congr rfl fun j _ => abs_of_nonneg (lamD_nonneg S j)
  have habs : |-1 + -RR S| = RR S + 1 := by rw [abs_of_nonpos (by linarith)]; ring
  unfold lamD
  rw [Fintype.sum_sum_type, sum_top]
  cases x <;> simp [ext, abs_neg, hsum, habs] <;> linarith

end FlipNCP.Hardness.Counter

/-! ### The counter `D(n) = D(n,1)` -/

namespace FlipNCP.Hardness

open Counter Lock

/-- Vertices of `D(n)`: `4n` vertices, level by level. -/
def CV : ℕ → Type
  | 0 => Empty
  | n + 1 => CV n ⊕ Top

instance instFintypeCV : (n : ℕ) → Fintype (CV n)
  | 0 => inferInstanceAs (Fintype Empty)
  | n + 1 => letI := instFintypeCV n; inferInstanceAs (Fintype (CV n ⊕ Top))

instance instDecEqCV : (n : ℕ) → DecidableEq (CV n)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | n + 1 => letI := instDecEqCV n; inferInstanceAs (DecidableEq (CV n ⊕ Top))

/-- **The counter `D(n,1)`** of the paper (`lem:counter`), in field form (pure Max-Cut: `h = 0`). -/
def counter : (n : ℕ) → Field (CV n)
  | 0 => ⟨fun _ _ => 0, fun _ => 0⟩
  | n + 1 => ext (counter n)

lemma card_CV (n : ℕ) : Fintype.card (CV n) = 4 * n := by
  induction n with
  | zero => exact Fintype.card_eq_zero (α := Empty)
  | succ n ih =>
    show Fintype.card (CV n ⊕ Top) = _
    rw [Fintype.card_sum, ih]; rfl

lemma counter_wf (n : ℕ) : (counter n).Wf := by
  induction n with
  | zero => exact ⟨fun u => u.elim, fun u => u.elim⟩
  | succ n ih => exact ext_wf (counter n) ih

lemma counter_isCut (n : ℕ) : ∀ j, (counter n).h j = 0 := by
  induction n with
  | zero => intro j; exact j.elim
  | succ n ih =>
    rintro (j | x)
    · exact ih j
    · rfl

lemma lam_counter_zero : lam (counter 0).sys = 0 :=
  Nat.le_zero.mp (lam_le _ fun _ vs _ => by
    cases vs with
    | nil => simp
    | cons v _ => exact v.elim)

/-- **Lemma 8, lower bound** (in the form `2^{n+1} - 2 ≤ L_t(D(n))`). -/
theorem counter_lower (n : ℕ) : 2 ^ (n + 1) ≤ lamFrom (counter n).sys t0 + 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ext_lower (counter n) (counter_wf n)
    have h : lamFrom (counter (n + 1)).sys t0 = lamFrom (ext (counter n)).sys t0 := rfl
    rw [h, pow_succ]; omega

/-- **Lemma 8, upper bound** (sharpened): `Λ(D(n)) + 8n + 10 ≤ 10·2^n`. -/
theorem counter_upper (n : ℕ) : lam (counter n).sys + 8 * n + 10 ≤ 10 * 2 ^ n := by
  induction n with
  | zero => simp [lam_counter_zero]
  | succ n ih =>
    have := ext_upper (counter n) (counter_wf n)
    have h : lam (counter (n + 1)).sys = lam (ext (counter n)).sys := rfl
    rw [card_CV] at this
    rw [h, pow_succ]; omega

/-- `λ_min(D(n)) ≥ 2·3^{n-1}` (used in the proof of `prop:P-np`), as `2·3^n ≤ 3λ_j`. -/
theorem counter_lamD (n : ℕ) : ∀ j, 2 * 3 ^ n ≤ 3 * lamD (counter n) j := by
  induction n with
  | zero => intro j; exact j.elim
  | succ n ih =>
    rintro (j | x)
    · have h : lamD (counter (n + 1)) (.inl j) = 3 * lamD (counter n) j :=
        lamD_ext_old (counter n) j
      rw [h, pow_succ]; have := ih j; linarith
    · have h := lamD_ext_top (counter n) x
      change RR (counter n) + 2 ≤ lamD (counter (n + 1)) (.inr x) at h
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hR0 : 0 ≤ RR (counter 0) := Finset.sum_nonneg fun j _ => lamD_nonneg _ j
        norm_num at h ⊢; linarith
      · have hsum : ∑ j : CV n, 2 * (3 : ℤ) ^ n ≤ ∑ j, 3 * lamD (counter n) j :=
          Finset.sum_le_sum fun j _ => ih j
        rw [Finset.sum_const, Finset.card_univ, card_CV, ← Finset.mul_sum] at hsum
        have hR : 3 * RR (counter n) = 3 * ∑ j, lamD (counter n) j := rfl
        simp only [nsmul_eq_mul] at hsum
        push_cast at hsum
        have h3 : (0 : ℤ) < 3 ^ n := by positivity
        have : (n : ℤ) ≥ 1 := by exact_mod_cast hn
        rw [pow_succ]; nlinarith

end FlipNCP.Hardness
