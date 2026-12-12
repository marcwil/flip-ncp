import FlipNCP.Hardness.Model

/-!
# The Partition star gadget (paper: `prop:Q-partition`)

Weak NP-hardness of deciding `Q` with `ε` part of the input. The gadget is a star with centre
`c` and leaves of weights `8a_1, …, 8a_k, 6, 5`, in units of `ε/2`. With the start free,
flipping `c` gains `8∑±a_i ± 6 ± 5` for arbitrary signs. That gain lies in `(0, 2]` (i.e. in
`(0, ε]`) iff `∑ ±a_i = 0` has a solution, i.e. iff the `a_i` admit an equal-sum partition
(`exists_centre_gain_iff`); it is then exactly `1`, and otherwise every positive centre gain
is `≥ 3` (`centre_gain_eq_one_or_ge_three`). Leaf flips have `|gain| ≥ 5` when all `a_i ≥ 1`
(`abs_leaf_gain_ge`).

The *gain* of a flip is the increase of the cut weight, `-σ_vφ_v` in the field model
(`Field.cutGain`). The padding of the paper (`lem:padding`, built from paths `P_13` and single
edges) is not formalized; its composition with the star uses only `lam_sum` (`FlipNCP/Hardness/Union.lean`). Polynomial-time computability is
left informal.
-/

namespace FlipNCP.Hardness

variable {V : Type*} [Fintype V]

/-- The gain of flipping `v`, i.e. the increase of the cut weight `const + E/2`:
`-σ_v φ_v`. A flip is improving iff its gain is positive. -/
def Field.cutGain (S : Field V) (σ : Spin V) (v : V) : ℤ := - (sgn (σ v) * S.phi σ v)

lemma Field.sys_iff_cutGain_pos (S : Field V) (σ : Spin V) (v : V) :
    S.sys σ v ↔ 0 < S.cutGain σ v := by
  unfold Field.sys Field.cutGain; omega

variable {k : ℕ}

/-- Vertices of the star: `none` is the centre, `some (inl i)` the leaf of `a_i`,
`some (inr false)` and `some (inr true)` the leaves of weight `6` and `5`. -/
abbrev StarV (k : ℕ) := Option (Fin k ⊕ Bool)

/-- The weight of the edge from the centre to a leaf. -/
def leafWeight (a : Fin k → ℕ) : Fin k ⊕ Bool → ℤ
  | Sum.inl i => 8 * a i
  | Sum.inr false => 6
  | Sum.inr true => 5

/-- The star, in field form (`J = -w`, `h = 0`). -/
def star (a : Fin k → ℕ) : Field (StarV k) where
  J x y := match x, y with
    | none, some l => - leafWeight a l
    | some l, none => - leafWeight a l
    | _, _ => 0
  h _ := 0

lemma star_wf (a : Fin k → ℕ) : (star a).Wf := by
  constructor
  · rintro (_ | l) (_ | l') <;> rfl
  · rintro (_ | l) <;> rfl

/-- The gain of flipping the centre: `∑_l w_l σ_c σ_l`. -/
lemma centre_gain (a : Fin k → ℕ) (σ : Spin (StarV k)) :
    (star a).cutGain σ none =
      8 * ∑ i, (a i : ℤ) * (sgn (σ none) * sgn (σ (some (Sum.inl i)))) +
        6 * (sgn (σ none) * sgn (σ (some (Sum.inr false)))) +
        5 * (sgn (σ none) * sgn (σ (some (Sum.inr true)))) := by
  simp only [Field.cutGain, Field.phi, star, Fintype.sum_option, Fintype.sum_sum_type,
    Fintype.sum_bool, leafWeight]
  simp only [zero_mul, zero_add, Finset.mul_sum]
  have : ∀ i, -(8 * (a i : ℤ)) * sgn (σ (some (Sum.inl i))) =
      - (8 * ((a i : ℤ) * sgn (σ (some (Sum.inl i))))) := fun i => by ring
  simp only [this, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have e : ∑ x, sgn (σ none) * (a x : ℤ) * sgn (σ (some (Sum.inl x))) =
      sgn (σ none) * ∑ x, (a x : ℤ) * sgn (σ (some (Sum.inl x))) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  ring_nf; rw [e]; ring

/-- The gain of flipping a leaf: `w_l σ_c σ_l`. -/
lemma leaf_gain (a : Fin k → ℕ) (σ : Spin (StarV k)) (l : Fin k ⊕ Bool) :
    (star a).cutGain σ (some l) = leafWeight a l * (sgn (σ none) * sgn (σ (some l))) := by
  simp [Field.cutGain, Field.phi, star, Fintype.sum_option]; ring

/-- The `a_i` admit an equal-sum partition. -/
def HasEqualPartition (a : Fin k → ℕ) : Prop :=
  ∃ I : Finset (Fin k), ∑ i ∈ I, a i = ∑ i ∈ Iᶜ, a i

lemma hasEqualPartition_iff (a : Fin k → ℕ) :
    HasEqualPartition a ↔ ∃ ε : Fin k → Bool, ∑ i, (a i : ℤ) * sgn (ε i) = 0 := by
  constructor
  · rintro ⟨I, hI⟩
    refine ⟨fun i => decide (i ∈ I), ?_⟩
    rw [← Finset.sum_add_sum_compl I]
    have h1 : ∑ i ∈ I, (a i : ℤ) * sgn (decide (i ∈ I)) = ∑ i ∈ I, (a i : ℤ) :=
      Finset.sum_congr rfl fun i hi => by simp [hi]
    have h2 : ∑ i ∈ Iᶜ, (a i : ℤ) * sgn (decide (i ∈ I)) = - ∑ i ∈ Iᶜ, (a i : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_compl.mp hi]
    rw [h1, h2]
    have := congrArg (Nat.cast (R := ℤ)) hI; push_cast at this; linarith
  · rintro ⟨ε, hε⟩
    refine ⟨Finset.univ.filter fun i => ε i = true, ?_⟩
    rw [← Finset.sum_add_sum_compl (Finset.univ.filter fun i => ε i = true)] at hε
    have h1 : ∑ i ∈ Finset.univ.filter (fun i => ε i = true), (a i : ℤ) * sgn (ε i) =
        ∑ i ∈ Finset.univ.filter (fun i => ε i = true), (a i : ℤ) :=
      Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
    have h2 : ∑ i ∈ (Finset.univ.filter fun i => ε i = true)ᶜ, (a i : ℤ) * sgn (ε i) =
        - ∑ i ∈ (Finset.univ.filter fun i => ε i = true)ᶜ, (a i : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have : ε i = false := by simpa using hi
      simp [this]
    rw [h1, h2] at hε
    have : ((∑ i ∈ Finset.univ.filter (fun i => ε i = true), a i : ℕ) : ℤ) =
        ((∑ i ∈ (Finset.univ.filter fun i => ε i = true)ᶜ, a i : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast this

lemma sgn_mul_sgn_eq_or (a b : Bool) : sgn a * sgn b = 1 ∨ sgn a * sgn b = -1 := by
  cases a <;> cases b <;> simp

/-- Every positive gain of the centre is `1` (exactly when `∑ ±a_i = 0` for the signs
`σ_cσ_i`) or at least `3`. -/
lemma centre_gain_eq_one_or_ge_three (a : Fin k → ℕ) (σ : Spin (StarV k))
    (hpos : 0 < (star a).cutGain σ none) :
    (star a).cutGain σ none = 1 ∨ 3 ≤ (star a).cutGain σ none := by
  rw [centre_gain] at hpos ⊢
  rcases sgn_mul_sgn_eq_or (σ none) (σ (some (Sum.inr false))) with h1 | h1 <;>
  rcases sgn_mul_sgn_eq_or (σ none) (σ (some (Sum.inr true))) with h2 | h2 <;>
  rw [h1, h2] at hpos ⊢ <;> omega

/-- **Partition star.** Some start gives the centre flip a gain in `(0, 2]` iff the `a_i`
admit an equal-sum partition. -/
theorem exists_centre_gain_iff (a : Fin k → ℕ) :
    (∃ σ : Spin (StarV k), 0 < (star a).cutGain σ none ∧ (star a).cutGain σ none ≤ 2) ↔
      HasEqualPartition a := by
  rw [hasEqualPartition_iff]
  constructor
  · rintro ⟨σ, hpos, hle⟩
    refine ⟨fun i => σ none == σ (some (Sum.inl i)), ?_⟩
    rw [centre_gain] at hpos hle
    have hS : ∑ i, (a i : ℤ) * (sgn (σ none) * sgn (σ (some (Sum.inl i)))) = 0 := by
      rcases sgn_mul_sgn_eq_or (σ none) (σ (some (Sum.inr false))) with h1 | h1 <;>
      rcases sgn_mul_sgn_eq_or (σ none) (σ (some (Sum.inr true))) with h2 | h2 <;>
      rw [h1, h2] at hpos hle <;> omega
    simp only [← sgn_mul_sgn]; exact hS
  · rintro ⟨ε, hε⟩
    let σ : Spin (StarV k) := fun
      | none => true
      | some (Sum.inl i) => ε i
      | some (Sum.inr b) => !b
    refine ⟨σ, ?_⟩
    rw [centre_gain]
    simp only [σ, sgn_true, one_mul, Bool.not_false, Bool.not_true, sgn_false, hε]
    norm_num

/-- The gain in the yes case is exactly `1`. -/
lemma centre_gain_eq_one_of_le_two (a : Fin k → ℕ) (σ : Spin (StarV k))
    (hpos : 0 < (star a).cutGain σ none) (hle : (star a).cutGain σ none ≤ 2) :
    (star a).cutGain σ none = 1 := by
  rcases centre_gain_eq_one_or_ge_three a σ hpos with h | h
  · exact h
  · omega

/-- Leaf flips have `|gain| ≥ 5` when all `a_i ≥ 1`. -/
lemma abs_leaf_gain_ge (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i) (σ : Spin (StarV k))
    (l : Fin k ⊕ Bool) : 5 ≤ |(star a).cutGain σ (some l)| := by
  rw [leaf_gain, abs_mul]
  rcases sgn_mul_sgn_eq_or (σ none) (σ (some l)) with h | h <;> rw [h] <;>
  rcases l with i | (_ | _) <;> simp [leafWeight]
  all_goals (have := ha ‹_›; omega)

end FlipNCP.Hardness
