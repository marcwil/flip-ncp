import FlipNCP.Hardness.Union

/-!
# Lemma M: from the field model to Max-Cut (paper: `lem:fields`)

Given a field instance `(J, h)` on `V`, the Max-Cut instance `toCut S Ω` has vertex set
`V ⊕ Bool`, where `g = inr false` is a *ground vertex* and `ℓ = inr true` a *heavy leaf*, and
weights `w_{uv} = -J_{uv}`, `w_{gv} = -h_v`, `w_{gℓ} = Ω`. As a field instance it has
`J' = -w` and no fields (`toCut_isCut`).

**Lemma M.** If `Ω > ∑_v |h_v|`, then `Λ_field ≤ Λ_cut ≤ 2 Λ_field + 1` (`lemmaM`).

Proof (as in the paper): put `σ'_v = σ_v σ_g` (`reduce`). A flip of `v ∈ V` is improving in
the cut instance iff it is improving in the field instance at `σ'` (`toCut_sys_inl`). The edge
`gℓ` outweighs everything else at `g` and is the only edge at `ℓ`, so `g` or `ℓ` can flip only
while `gℓ` is uncut (`toCut_sys_ground`, `toCut_sys_leaf`), and afterwards it is cut forever.
So a run contains at most one flip of `{g, ℓ}`, and before and after it, it is a field run.
-/

set_option linter.unusedSectionVars false

namespace FlipNCP.Hardness

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Field

/-- The ground vertex. -/
abbrev gnd : V ⊕ Bool := Sum.inr false
/-- The heavy leaf. -/
abbrev leaf : V ⊕ Bool := Sum.inr true

/-- The Max-Cut realisation of a field instance via a ground vertex and a heavy leaf. -/
def toCut (S : Field V) (Ω : ℤ) : Field (V ⊕ Bool) where
  J x y := match x, y with
    | Sum.inl u, Sum.inl v => S.J u v
    | Sum.inl v, Sum.inr false => S.h v
    | Sum.inr false, Sum.inl v => S.h v
    | Sum.inr false, Sum.inr true => -Ω
    | Sum.inr true, Sum.inr false => -Ω
    | _, _ => 0
  h _ := 0

omit [Fintype V] [DecidableEq V] in
lemma toCut_isCut (S : Field V) (Ω : ℤ) : (S.toCut Ω).IsCut := fun _ => rfl

omit [Fintype V] [DecidableEq V] in
lemma toCut_wf {S : Field V} (hS : S.Wf) (Ω : ℤ) : (S.toCut Ω).Wf := by
  constructor
  · rintro (u | (_ | _)) (v | (_ | _)) <;> simp [toCut, hS.1]
  · rintro (v | (_ | _)) <;> simp [toCut, hS.2]

/-- The field-model state seen by the base vertices: `σ'_v = σ_v σ_g`. -/
def reduce (σ : Spin (V ⊕ Bool)) : Spin V := fun v => σ (Sum.inl v) == σ gnd

omit [Fintype V] in
lemma reduce_flip_inl (σ : Spin (V ⊕ Bool)) (v : V) :
    reduce (flip σ (Sum.inl v)) = flip (reduce σ) v := by
  funext u
  by_cases h : u = v
  · subst h; simp only [reduce, flip_of_ne σ (show (gnd : V ⊕ Bool) ≠ Sum.inl u by simp),
      flip_self]
    generalize σ (Sum.inl u) = a; generalize σ gnd = b; cases a <;> cases b <;> rfl
  · simp [reduce, flip_of_ne _ h, flip_of_ne σ (show (Sum.inl u : V ⊕ Bool) ≠ Sum.inl v by simpa),
      flip_of_ne σ (show (gnd : V ⊕ Bool) ≠ Sum.inl v by simp)]

omit [DecidableEq V] in
lemma phi_toCut_inl (S : Field V) (Ω : ℤ) (σ : Spin (V ⊕ Bool)) (v : V) :
    (S.toCut Ω).phi σ (Sum.inl v) =
      ∑ u, S.J u v * sgn (σ (Sum.inl u)) + S.h v * sgn (σ gnd) := by
  simp [phi, toCut, Fintype.sum_sum_type]

/-- Base flips of the cut instance are the field instance's flips at `σ' = reduce σ`. -/
lemma toCut_sys_inl (S : Field V) (Ω : ℤ) (σ : Spin (V ⊕ Bool)) (v : V) :
    (S.toCut Ω).sys σ (Sum.inl v) ↔ S.sys (reduce σ) v := by
  unfold sys
  rw [phi_toCut_inl]
  unfold phi reduce
  simp only [← sgn_mul_sgn]
  have hg := sgn_mul_self (σ gnd)
  have : sgn (σ (Sum.inl v)) * sgn (σ gnd) *
      (S.h v + ∑ u, S.J u v * (sgn (σ (Sum.inl u)) * sgn (σ gnd))) =
      sgn (σ (Sum.inl v)) * (∑ u, S.J u v * sgn (σ (Sum.inl u)) + S.h v * sgn (σ gnd)) := by
    have e : ∑ u, S.J u v * (sgn (σ (Sum.inl u)) * sgn (σ gnd)) =
        (∑ u, S.J u v * sgn (σ (Sum.inl u))) * sgn (σ gnd) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]; linear_combination (sgn (σ (Sum.inl v)) * ∑ u, S.J u v * sgn (σ (Sum.inl u))) * hg
  rw [this]

omit [DecidableEq V] in
lemma abs_sum_h_le (S : Field V) (τ : V → Bool) (c : Bool) :
    |∑ v, S.h v * (sgn (τ v) * sgn c)| ≤ ∑ v, |S.h v| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  simp [abs_mul, abs_sgn]

/-- The ground vertex may flip iff the heavy edge `gℓ` is uncut. -/
lemma toCut_sys_ground (S : Field V) {Ω : ℤ} (hΩ : ∑ v, |S.h v| < Ω) (σ : Spin (V ⊕ Bool)) :
    (S.toCut Ω).sys σ gnd ↔ σ gnd = σ leaf := by
  have hphi : (S.toCut Ω).phi σ gnd = ∑ v, S.h v * sgn (σ (Sum.inl v)) - Ω * sgn (σ leaf) := by
    simp [phi, toCut, Fintype.sum_sum_type]; ring
  unfold sys; rw [hphi, mul_sub, Finset.mul_sum]
  have hb := abs_le.mp (abs_sum_h_le S (fun v => σ (Sum.inl v)) (σ gnd))
  have e : ∑ v, sgn (σ gnd) * (S.h v * sgn (σ (Sum.inl v))) =
      ∑ v, S.h v * (sgn (σ (Sum.inl v)) * sgn (σ gnd)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have e2 : sgn (σ gnd) * (Ω * sgn (σ leaf)) = Ω * sgn (σ gnd == σ leaf) := by
    rw [← sgn_mul_sgn]; ring
  rw [e, e2]
  by_cases hgl : σ gnd = σ leaf
  · simp only [hgl, beq_self_eq_true, sgn_true, mul_one, iff_true]; rw [hgl] at hb; linarith
  · have : (σ gnd == σ leaf) = false := by simpa using hgl
    simp only [this, sgn_false, hgl, iff_false, not_lt]; linarith

/-- The heavy leaf may flip iff the heavy edge `gℓ` is uncut. -/
lemma toCut_sys_leaf (S : Field V) {Ω : ℤ} (hΩ : 0 < Ω) (σ : Spin (V ⊕ Bool)) :
    (S.toCut Ω).sys σ leaf ↔ σ gnd = σ leaf := by
  have hphi : (S.toCut Ω).phi σ leaf = -Ω * sgn (σ gnd) := by
    simp [phi, toCut, Fintype.sum_sum_type]
  unfold sys; rw [hphi]
  have e2 : sgn (σ leaf) * (-Ω * sgn (σ gnd)) = -Ω * sgn (σ gnd == σ leaf) := by
    rw [← sgn_mul_sgn]; ring
  rw [e2]
  by_cases hgl : σ gnd = σ leaf
  · simp only [hgl, beq_self_eq_true, sgn_true, mul_one, iff_true]; linarith
  · have : (σ gnd == σ leaf) = false := by simpa using hgl
    simp only [this, sgn_false, hgl, iff_false, not_lt]; linarith

/-- Runs that only flip base vertices are field runs of the reduced state. -/
lemma isRun_reduce (S : Field V) (Ω : ℤ) :
    ∀ {σ : Spin (V ⊕ Bool)} {vs : List (V ⊕ Bool)}, (∀ x ∈ vs, x.isLeft) →
      IsRun (S.toCut Ω).sys σ vs → ∃ l : List V, l.length = vs.length ∧ IsRun S.sys (reduce σ) l
  | _, [], _, _ => ⟨[], rfl, trivial⟩
  | σ, Sum.inl v :: vs, hl, h => by
    obtain ⟨l, hll, hr⟩ := isRun_reduce S Ω (fun x hx => hl x (by simp [hx])) h.2
    refine ⟨v :: l, by simp [hll], (toCut_sys_inl S Ω σ v).mp h.1, ?_⟩
    rwa [← reduce_flip_inl]
  | _, Sum.inr _ :: _, hl, _ => by simp at hl

/-- Field runs lift to the cut instance. -/
lemma isRun_lift (S : Field V) (Ω : ℤ) :
    ∀ (σ : Spin (V ⊕ Bool)) (l : List V), IsRun S.sys (reduce σ) l →
      IsRun (S.toCut Ω).sys σ (l.map Sum.inl)
  | _, [], _ => trivial
  | σ, v :: l, h => by
    refine ⟨(toCut_sys_inl S Ω σ v).mpr h.1, isRun_lift S Ω _ l ?_⟩
    rw [reduce_flip_inl]; exact h.2

/-- A run of the cut instance flips `g` or `ℓ` at most once. -/
lemma filter_isRight_length_le_one (S : Field V) {Ω : ℤ} (hΩ : ∑ v, |S.h v| < Ω)
    {σ : Spin (V ⊕ Bool)} {vs : List (V ⊕ Bool)} (h : IsRun (S.toCut Ω).sys σ vs) :
    (vs.filter Sum.isRight).length ≤ 1 := by
  have hΩ0 : 0 < Ω := lt_of_le_of_lt (Finset.sum_nonneg fun v _ => abs_nonneg _) hΩ
  let Φ : Spin (V ⊕ Bool) → ℕ := fun τ => if τ gnd = τ leaf then 1 else 0
  have key := filter_length_le_of_potential (R := (S.toCut Ω).sys) Sum.isRight Φ ?_ ?_ h
  · exact key.trans (by simp only [Φ]; split_ifs <;> simp)
  · rintro τ (v | b) hv
    · simp only [Φ, flip_of_ne τ (show (gnd : V ⊕ Bool) ≠ Sum.inl v by simp),
        flip_of_ne τ (show (leaf : V ⊕ Bool) ≠ Sum.inl v by simp), le_refl]
    · cases b
      · have := (toCut_sys_ground S hΩ τ).mp hv
        simp [Φ, this, flip_of_ne τ (show (leaf : V ⊕ Bool) ≠ gnd by simp)]
      · have := (toCut_sys_leaf S hΩ0 τ).mp hv
        simp [Φ, this, flip_of_ne τ (show (gnd : V ⊕ Bool) ≠ leaf by simp)]
  · rintro τ (v | b) hv hA
    · simp at hA
    · cases b
      · have := (toCut_sys_ground S hΩ τ).mp hv
        simp [Φ, this, flip_of_ne τ (show (leaf : V ⊕ Bool) ≠ gnd by simp)]
      · have := (toCut_sys_leaf S hΩ0 τ).mp hv
        simp [Φ, this, flip_of_ne τ (show (gnd : V ⊕ Bool) ≠ leaf by simp)]

lemma forall_isLeft_of_filter_nil {l : List (V ⊕ Bool)} (h : l.filter Sum.isRight = []) :
    ∀ x ∈ l, x.isLeft := by
  intro x hx
  have := List.filter_eq_nil_iff.mp h x hx
  cases x <;> simp_all

/-- **Lemma M.** `Λ_field ≤ Λ_cut ≤ 2 Λ_field + 1` for `Ω > ∑_v |h_v|`. -/
theorem lemmaM (S : Field V) (hS : S.Wf) {Ω : ℤ} (hΩ : ∑ v, |S.h v| < Ω) :
    lam S.sys ≤ lam (S.toCut Ω).sys ∧ lam (S.toCut Ω).sys ≤ 2 * lam S.sys + 1 := by
  have hb := S.bounded hS
  have hbc := (S.toCut Ω).bounded (toCut_wf hS Ω)
  constructor
  · obtain ⟨t, l, hr, hl⟩ := exists_run_length_eq_lam hb
    let σ₀ : Spin (V ⊕ Bool) := Sum.elim t (fun b => !b)
    have hred : reduce σ₀ = t := by funext v; simp [reduce, σ₀]
    have := length_le_lam hbc (isRun_lift S Ω σ₀ l (hred ▸ hr))
    simpa [hl] using this
  · apply lam_le
    intro σ vs h
    by_cases hy : ∃ y ∈ vs, y.isRight
    · obtain ⟨y, hy, hyr⟩ := hy
      obtain ⟨a, c, rfl⟩ := List.append_of_mem hy
      have h1 := filter_isRight_length_le_one S hΩ h
      rw [List.filter_append, List.filter_cons_of_pos hyr] at h1
      simp only [List.length_append, List.length_cons] at h1
      have ha : a.filter Sum.isRight = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hc : c.filter Sum.isRight = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [isRun_append, isRun_cons] at h
      obtain ⟨la, hla, hra⟩ := isRun_reduce S Ω (forall_isLeft_of_filter_nil ha) h.1
      obtain ⟨lc, hlc, hrc⟩ := isRun_reduce S Ω (forall_isLeft_of_filter_nil hc) h.2.2
      have e1 := length_le_lam hb hra
      have e2 := length_le_lam hb hrc
      simp only [List.length_append, List.length_cons]
      omega
    · simp only [not_exists, not_and, Bool.not_eq_true] at hy
      have hl : ∀ x ∈ vs, x.isLeft := fun x hx => by
        have := hy x hx; cases x <;> simp_all
      obtain ⟨l, hll, hr⟩ := isRun_reduce S Ω hl h
      have := length_le_lam hb hr
      omega

end Field

end FlipNCP.Hardness
