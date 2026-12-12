import FlipNCP.Hardness.Model

/-!
# Disjoint unions: longest runs add

Paper `lem:disjoint` (disjoint components interleave freely and their gains add): the longest improving run of a disjoint union is the sum of the longest runs of the
components, both from any start (`lam_sum`) and from a fixed start (`lamFrom_sum`).

The statement is proved for arbitrary flip systems whose allowed moves on each side depend
only on that side (`FlipSys.sum`); `Field.sum_sys` shows that the disjoint union of two field
instances (block-diagonal couplings) is such a system.
-/

set_option linter.unusedSectionVars false

namespace FlipNCP.Hardness

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- The disjoint union of two flip systems: a vertex of one side may flip iff it may flip in
its own system, given the restriction of the state to that side. -/
def FlipSys.sum (R₁ : FlipSys V) (R₂ : FlipSys W) : FlipSys (V ⊕ W) :=
  fun σ x => Sum.elim (R₁ (σ ∘ Sum.inl)) (R₂ (σ ∘ Sum.inr)) x

@[simp] lemma flip_inl_comp_inl (σ : Spin (V ⊕ W)) (v : V) :
    flip σ (Sum.inl v) ∘ Sum.inl = flip (σ ∘ Sum.inl) v := by
  funext z; by_cases h : z = v
  · subst h; simp
  · simp [flip_of_ne _ h, flip_of_ne σ (show Sum.inl z ≠ (Sum.inl v : V ⊕ W) by simpa using h)]

@[simp] lemma flip_inl_comp_inr (σ : Spin (V ⊕ W)) (v : V) :
    flip σ (Sum.inl v) ∘ Sum.inr = σ ∘ Sum.inr := by
  funext z; simp [flip_of_ne σ (show Sum.inr z ≠ (Sum.inl v : V ⊕ W) by simp)]

@[simp] lemma flip_inr_comp_inr (σ : Spin (V ⊕ W)) (w : W) :
    flip σ (Sum.inr w) ∘ Sum.inr = flip (σ ∘ Sum.inr) w := by
  funext z; by_cases h : z = w
  · subst h; simp
  · simp [flip_of_ne _ h, flip_of_ne σ (show Sum.inr z ≠ (Sum.inr w : V ⊕ W) by simpa using h)]

@[simp] lemma flip_inr_comp_inl (σ : Spin (V ⊕ W)) (w : W) :
    flip σ (Sum.inr w) ∘ Sum.inl = σ ∘ Sum.inl := by
  funext z; simp [flip_of_ne σ (show Sum.inl z ≠ (Sum.inr w : V ⊕ W) by simp)]

/-- The moves of a mixed list on the left side. -/
def leftPart (vs : List (V ⊕ W)) : List V := vs.filterMap Sum.getLeft?

/-- The moves of a mixed list on the right side. -/
def rightPart (vs : List (V ⊕ W)) : List W := vs.filterMap Sum.getRight?

omit [DecidableEq V] [DecidableEq W] in
lemma length_leftPart_add_rightPart (vs : List (V ⊕ W)) :
    (leftPart vs).length + (rightPart vs).length = vs.length := by
  induction vs with
  | nil => rfl
  | cons x vs ih =>
    cases x <;> simp [leftPart, rightPart, List.filterMap_cons] at ih ⊢ <;> omega

variable {R₁ : FlipSys V} {R₂ : FlipSys W}

/-- A run of the union restricts to runs of both sides. -/
lemma IsRun.sum_parts :
    ∀ {σ : Spin (V ⊕ W)} {vs : List (V ⊕ W)}, IsRun (FlipSys.sum R₁ R₂) σ vs →
      IsRun R₁ (σ ∘ Sum.inl) (leftPart vs) ∧ IsRun R₂ (σ ∘ Sum.inr) (rightPart vs)
  | _, [], _ => ⟨trivial, trivial⟩
  | σ, Sum.inl v :: vs, h => by
    have ih := IsRun.sum_parts h.2
    simp only [flip_inl_comp_inl, flip_inl_comp_inr] at ih
    exact ⟨⟨h.1, ih.1⟩, ih.2⟩
  | σ, Sum.inr w :: vs, h => by
    have ih := IsRun.sum_parts h.2
    simp only [flip_inr_comp_inr, flip_inr_comp_inl] at ih
    exact ⟨ih.1, ⟨h.1, ih.2⟩⟩

lemma isRun_map_inl :
    ∀ (σ : Spin (V ⊕ W)) (l : List V),
      IsRun (FlipSys.sum R₁ R₂) σ (l.map Sum.inl) ↔ IsRun R₁ (σ ∘ Sum.inl) l
  | _, [] => by simp
  | σ, v :: l => by
    simp only [List.map_cons, isRun_cons, isRun_map_inl _ l, flip_inl_comp_inl]; rfl

lemma isRun_map_inr :
    ∀ (σ : Spin (V ⊕ W)) (l : List W),
      IsRun (FlipSys.sum R₁ R₂) σ (l.map Sum.inr) ↔ IsRun R₂ (σ ∘ Sum.inr) l
  | _, [] => by simp
  | σ, v :: l => by
    simp only [List.map_cons, isRun_cons, isRun_map_inr _ l, flip_inr_comp_inr]; rfl

lemma final_map_inl_comp_inr :
    ∀ (σ : Spin (V ⊕ W)) (l : List V), final σ (l.map Sum.inl) ∘ Sum.inr = σ ∘ Sum.inr
  | _, [] => rfl
  | σ, v :: l => by simp [final_map_inl_comp_inr _ l]

/-- Runs of the two sides combine into a run of the union, of the summed length. -/
lemma IsRun.sum_combine {σ₁ : Spin V} {σ₂ : Spin W} {l₁ : List V} {l₂ : List W}
    (h₁ : IsRun R₁ σ₁ l₁) (h₂ : IsRun R₂ σ₂ l₂) :
    IsRun (FlipSys.sum R₁ R₂) (Sum.elim σ₁ σ₂) (l₁.map Sum.inl ++ l₂.map Sum.inr) := by
  rw [isRun_append, isRun_map_inl, isRun_map_inr, final_map_inl_comp_inr]
  exact ⟨h₁, h₂⟩

lemma bounded_sum (h₁ : Bounded R₁) (h₂ : Bounded R₂) : Bounded (FlipSys.sum R₁ R₂) :=
  ⟨lam R₁ + lam R₂, fun σ vs h => by
    have hp := h.sum_parts
    rw [← length_leftPart_add_rightPart vs]
    exact add_le_add (length_le_lam h₁ hp.1) (length_le_lam h₂ hp.2)⟩

/-- **Longest runs add over disjoint unions** (from any start). -/
theorem lam_sum (h₁ : Bounded R₁) (h₂ : Bounded R₂) :
    lam (FlipSys.sum R₁ R₂) = lam R₁ + lam R₂ := by
  apply le_antisymm
  · apply lam_le
    intro σ vs h
    have hp := h.sum_parts
    rw [← length_leftPart_add_rightPart vs]
    exact add_le_add (length_le_lam h₁ hp.1) (length_le_lam h₂ hp.2)
  · obtain ⟨σ₁, l₁, hr₁, hl₁⟩ := exists_run_length_eq_lam h₁
    obtain ⟨σ₂, l₂, hr₂, hl₂⟩ := exists_run_length_eq_lam h₂
    have := length_le_lam (bounded_sum h₁ h₂) (hr₁.sum_combine hr₂)
    simpa [hl₁, hl₂] using this

/-- **Longest runs add over disjoint unions** (from a fixed start). -/
theorem lamFrom_sum (h₁ : Bounded R₁) (h₂ : Bounded R₂) (t₁ : Spin V) (t₂ : Spin W) :
    lamFrom (FlipSys.sum R₁ R₂) (Sum.elim t₁ t₂) = lamFrom R₁ t₁ + lamFrom R₂ t₂ := by
  apply le_antisymm
  · apply lamFrom_le
    intro vs h
    have hp := h.sum_parts
    rw [← length_leftPart_add_rightPart vs]
    exact add_le_add (length_le_lamFrom h₁ hp.1) (length_le_lamFrom h₂ hp.2)
  · obtain ⟨l₁, hr₁, hl₁⟩ := exists_run_length_eq_lamFrom h₁ t₁
    obtain ⟨l₂, hr₂, hl₂⟩ := exists_run_length_eq_lamFrom h₂ t₂
    have := length_le_lamFrom (bounded_sum h₁ h₂) (hr₁.sum_combine hr₂)
    simpa [hl₁, hl₂] using this

/-! ### Disjoint union of field instances -/

namespace Field

/-- The disjoint union of two field instances (block-diagonal couplings). -/
def sum (S₁ : Field V) (S₂ : Field W) : Field (V ⊕ W) where
  J x y := match x, y with
    | Sum.inl u, Sum.inl v => S₁.J u v
    | Sum.inr u, Sum.inr v => S₂.J u v
    | _, _ => 0
  h := Sum.elim S₁.h S₂.h

omit [DecidableEq V] [DecidableEq W] in
lemma sum_wf {S₁ : Field V} {S₂ : Field W} (h₁ : S₁.Wf) (h₂ : S₂.Wf) : (S₁.sum S₂).Wf := by
  constructor
  · rintro (u | u) (v | v) <;> simp [sum, h₁.1, h₂.1]
  · rintro (v | v) <;> simp [sum, h₁.2, h₂.2]

variable [Fintype V] [Fintype W]

omit [DecidableEq V] [DecidableEq W] in
/-- The improving flips of a disjoint union of field instances are those of `FlipSys.sum`. -/
lemma sum_sys (S₁ : Field V) (S₂ : Field W) (σ : Spin (V ⊕ W)) (x : V ⊕ W) :
    (S₁.sum S₂).sys σ x ↔ FlipSys.sum S₁.sys S₂.sys σ x := by
  rcases x with v | v <;> simp [sys, phi, sum, FlipSys.sum, Fintype.sum_sum_type]

lemma lam_sum (S₁ : Field V) (S₂ : Field W) (h₁ : S₁.Wf) (h₂ : S₂.Wf) :
    lam (S₁.sum S₂).sys = lam S₁.sys + lam S₂.sys := by
  have : (S₁.sum S₂).sys = FlipSys.sum S₁.sys S₂.sys := by
    funext σ x; exact propext (sum_sys S₁ S₂ σ x)
  rw [this, Hardness.lam_sum (S₁.bounded h₁) (S₂.bounded h₂)]

lemma lamFrom_sum (S₁ : Field V) (S₂ : Field W) (h₁ : S₁.Wf) (h₂ : S₂.Wf)
    (t₁ : Spin V) (t₂ : Spin W) :
    lamFrom (S₁.sum S₂).sys (Sum.elim t₁ t₂) = lamFrom S₁.sys t₁ + lamFrom S₂.sys t₂ := by
  have : (S₁.sum S₂).sys = FlipSys.sum S₁.sys S₂.sys := by
    funext σ x; exact propext (sum_sys S₁ S₂ σ x)
  rw [this, Hardness.lamFrom_sum (S₁.bounded h₁) (S₂.bounded h₂)]

end Field

end FlipNCP.Hardness
