import FlipNCP.Basic

/-!
# The verifier, `P`, `Q`, and completeness (paper: `sec:prelim-PQ`, `prop:completeness`)

* `Accepts G w ε σ₀ vs`: the verifier `V` (paper: `sec:prelim-PQ`) accepts the certificate
  `(σ₀, vs)`: `vs` has length `b = 5n`, every gain is `> 0`, and the total gain is `≤ ε`.
  Malformedness is handled by typing (vertices are `Fin n`) plus the length check.
* `Q G w ε`: some certificate is accepted.
* `threshold G ε = b (⌊2m/ε⌋ + 1)` (paper: `sec:prelim-PQ`), and `P G w T`: some improving execution of at
  least `T` moves exists.
* `completeness`: paper `prop:completeness`, `P → Q`, for all weights in `[-1,1]^E`.

Completeness is proved for an arbitrary block length `b` (`completeness_blockLen`) and then
specialised to `b = 5n`.
-/

open Classical

noncomputable section

namespace FlipNCP

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- Verifier with block length `b`. -/
def AcceptsLen (b : ℕ) (w : G.edgeSet → ℝ) (ε : ℝ) (σ₀ : Cut n) (vs : List (Fin n)) : Prop :=
  vs.length = b ∧ Improving G w σ₀ vs ∧ ∑ i ∈ Finset.range b, gain G w σ₀ vs i ≤ ε

/-- The block length `b = 5n`. -/
abbrev blockLen (n : ℕ) : ℕ := 5 * n

/-- The verifier `V` (paper: `sec:prelim-PQ`). -/
abbrev Accepts (w : G.edgeSet → ℝ) (ε : ℝ) (σ₀ : Cut n) (vs : List (Fin n)) : Prop :=
  AcceptsLen G (blockLen n) w ε σ₀ vs

/-- `Q(G,w)`: an accepting certificate exists. -/
def Q (w : G.edgeSet → ℝ) (ε : ℝ) : Prop := ∃ σ₀ vs, Accepts G w ε σ₀ vs

/-- The threshold `T = b (⌊2m/ε⌋ + 1)` (paper: `sec:prelim-PQ`), for a block length `b`. -/
def thresholdLen (b : ℕ) (ε : ℝ) : ℕ := b * (⌊2 * (numEdges G : ℝ) / ε⌋₊ + 1)

/-- The threshold `T` with `b = 5n`. -/
abbrev threshold (ε : ℝ) : ℕ := thresholdLen G (blockLen n) ε

/-- `P(G,w)`: some starting cut has an improving execution of at least `T` moves. -/
def P (w : G.edgeSet → ℝ) (T : ℕ) : Prop :=
  ∃ σ₀ vs, T ≤ vs.length ∧ Improving G w σ₀ vs

/-! ### Blocks of an execution -/

/-- Cuts inside the `j`-th block are cuts of the whole execution. -/
lemma block_cutAt (σ₀ : Cut n) (vs : List (Fin n)) (b j : ℕ) {t : ℕ} (ht : t ≤ b) :
    cutAt (cutAt σ₀ vs (j * b)) ((vs.drop (j * b)).take b) t = cutAt σ₀ vs (j * b + t) := by
  rw [cutAt_take _ _ ht, cutAt_drop]

lemma block_gain (w : G.edgeSet → ℝ) (σ₀ : Cut n) (vs : List (Fin n)) (b j : ℕ) {t : ℕ}
    (ht : t < b) :
    gain G w (cutAt σ₀ vs (j * b)) ((vs.drop (j * b)).take b) t = gain G w σ₀ vs (j * b + t) := by
  unfold gain
  rw [block_cutAt σ₀ vs b j ht, block_cutAt σ₀ vs b j ht.le, Nat.add_assoc]

/-- Completeness for an arbitrary block length `b`. -/
theorem completeness_blockLen (b : ℕ) (w : G.edgeSet → ℝ) (hw : ∀ e, w e ∈ Set.Icc (-1 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) (hP : P G w (thresholdLen G b ε)) :
    ∃ σ₀ vs, AcceptsLen G b w ε σ₀ vs := by
  obtain ⟨σ₀, vs, hlen, himp⟩ := hP
  set k := ⌊2 * (numEdges G : ℝ) / ε⌋₊ + 1 with hk
  -- `k ε > 2m`
  have hkε : 2 * (numEdges G : ℝ) < k * ε := by
    have h := Nat.lt_floor_add_one (2 * (numEdges G : ℝ) / ε)
    rw [div_lt_iff₀ hε] at h
    simpa [hk] using h
  by_contra hno
  push Not at hno
  -- every block `j < k` gains more than `ε`
  have hblock : ∀ j < k, ε < cutWeight G w (cutAt σ₀ vs (j * b + b)) -
      cutWeight G w (cutAt σ₀ vs (j * b)) := by
    intro j hj
    have hjb : (j + 1) * b ≤ vs.length := by
      calc (j + 1) * b ≤ k * b := Nat.mul_le_mul_right _ hj
        _ = thresholdLen G b ε := by simp [thresholdLen, hk, Nat.mul_comm]
        _ ≤ vs.length := hlen
    set L := (vs.drop (j * b)).take b
    have hL : L.length = b := by
      simp only [L, List.length_take, List.length_drop]
      have : b ≤ vs.length - j * b := by
        rw [Nat.add_mul, one_mul] at hjb; omega
      omega
    have himpL : Improving G w (cutAt σ₀ vs (j * b)) L := by
      intro t ht
      rw [hL] at ht
      rw [block_gain G w σ₀ vs b j ht]
      apply himp
      rw [Nat.add_mul, one_mul] at hjb; omega
    have h := hno (cutAt σ₀ vs (j * b)) L
    have hsum : ε < ∑ i ∈ Finset.range b, gain G w (cutAt σ₀ vs (j * b)) L i := by
      by_contra hle; push Not at hle; exact h ⟨hL, himpL, hle⟩
    rw [sum_gain, block_cutAt σ₀ vs b j le_rfl] at hsum
    exact hsum
  -- telescoping over the `k` blocks
  have htel : ∑ j ∈ Finset.range k, (cutWeight G w (cutAt σ₀ vs (j * b + b)) -
      cutWeight G w (cutAt σ₀ vs (j * b))) =
      cutWeight G w (cutAt σ₀ vs (k * b)) - cutWeight G w σ₀ := by
    have := Finset.sum_range_sub (fun j => cutWeight G w (cutAt σ₀ vs (j * b))) k
    simp only [Nat.succ_mul, Nat.zero_mul, cutAt_zero] at this
    exact this
  have hlow : (k : ℝ) * ε < cutWeight G w (cutAt σ₀ vs (k * b)) - cutWeight G w σ₀ := by
    rw [← htel]
    calc (k : ℝ) * ε = ∑ _j ∈ Finset.range k, ε := by simp
      _ < _ := Finset.sum_lt_sum_of_nonempty (by simp [hk]) (fun j hj => hblock j (Finset.mem_range.mp hj))
  have habs : ∀ σ, |cutWeight G w σ| ≤ numEdges G := abs_cutWeight_le G w
    (fun e => abs_le.mpr ⟨(hw e).1, (hw e).2⟩)
  have h1 := abs_le.mp (habs (cutAt σ₀ vs (k * b)))
  have h2 := abs_le.mp (habs σ₀)
  linarith

/-- **Completeness** (paper: `prop:completeness`). For every `w ∈ [-1,1]^E` and `ε > 0`, `P → Q`. -/
theorem completeness (w : G.edgeSet → ℝ) (hw : ∀ e, w e ∈ Set.Icc (-1 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) (hP : P G w (threshold G ε)) : Q G w ε :=
  completeness_blockLen G (blockLen n) w hw hε hP

end FlipNCP
