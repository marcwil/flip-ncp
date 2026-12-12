import Mathlib

/-!
# The model (paper: `sec:prelim-flip`)

A simple graph `G` on `Fin n`, edge weights `w : G.edgeSet → ℝ`, cuts `σ : Fin n → Bool`
(the paper's `σ ∈ {-1,1}^V`, with `true`/`false` naming the two sides), the cut weight
`F_w(σ) = ∑_{e ∈ E} w_e · 1{σ(u) ≠ σ(v)}`, single-vertex flips, executions given by a
starting cut and a list of flipped vertices, and their gains.

Everything is classical and noncomputable: we only reason about these objects.
-/

open Classical

noncomputable section

namespace FlipNCP

variable {n : ℕ}

/-- A cut of `Fin n`: the side of each vertex. -/
abbrev Cut (n : ℕ) := Fin n → Bool

/-- Flip vertex `v` to the other side. -/
def flipAt (σ : Cut n) (v : Fin n) : Cut n := Function.update σ v (!σ v)

@[simp] lemma flipAt_self (σ : Cut n) (v : Fin n) : flipAt σ v v = !σ v := by
  simp [flipAt]

lemma flipAt_of_ne (σ : Cut n) {v z : Fin n} (h : z ≠ v) : flipAt σ v z = σ z := by
  simp [flipAt, Function.update_of_ne h]

/-- `cutInd σ e = 1` if the (unordered) pair `e` is cut by `σ`, else `0`. -/
def cutInd (σ : Cut n) : Sym2 (Fin n) → ℤ :=
  Sym2.lift ⟨fun u v => if σ u ≠ σ v then 1 else 0, fun u v => by simp [ne_comm]⟩

@[simp] lemma cutInd_mk (σ : Cut n) (u v : Fin n) :
    cutInd σ s(u, v) = if σ u ≠ σ v then 1 else 0 := rfl

variable (G : SimpleGraph (Fin n))

/-- Number of edges `m`. -/
abbrev numEdges : ℕ := Fintype.card G.edgeSet

/-- The cut weight `F_w(σ)`. -/
def cutWeight (w : G.edgeSet → ℝ) (σ : Cut n) : ℝ :=
  ∑ e : G.edgeSet, w e * (cutInd σ e.1 : ℝ)

/-- For weights in `[-1,1]`, every cut weight lies in `[-m, m]`. -/
lemma abs_cutWeight_le (w : G.edgeSet → ℝ) (hw : ∀ e, |w e| ≤ 1) (σ : Cut n) :
    |cutWeight G w σ| ≤ numEdges G := by
  unfold cutWeight numEdges
  calc |∑ e : G.edgeSet, w e * (cutInd σ e.1 : ℝ)|
      ≤ ∑ e : G.edgeSet, |w e * (cutInd σ e.1 : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e : G.edgeSet, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro e _
        rw [abs_mul]
        have h1 : |(cutInd σ e.1 : ℝ)| ≤ 1 := by
          induction e.1 using Sym2.ind with
          | _ u v => by_cases h : σ u ≠ σ v <;> simp [h]
        calc |w e| * |(cutInd σ e.1 : ℝ)| ≤ 1 * 1 :=
              mul_le_mul (hw e) h1 (abs_nonneg _) zero_le_one
          _ = 1 := by ring
    _ = Fintype.card G.edgeSet := by simp

/-! ### Executions -/

/-- The cut after the first `k` moves of `vs`, starting from `σ₀`. -/
def cutAt (σ₀ : Cut n) (vs : List (Fin n)) (k : ℕ) : Cut n :=
  (vs.take k).foldl flipAt σ₀

@[simp] lemma cutAt_zero (σ₀ : Cut n) (vs : List (Fin n)) : cutAt σ₀ vs 0 = σ₀ := by
  simp [cutAt]

lemma cutAt_succ (σ₀ : Cut n) (vs : List (Fin n)) {k : ℕ} (hk : k < vs.length) :
    cutAt σ₀ vs (k + 1) = flipAt (cutAt σ₀ vs k) vs[k] := by
  unfold cutAt
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.foldl_append]
  rfl

/-- Running the moves `i, i+1, …` from the cut reached after `i` moves. -/
lemma cutAt_drop (σ₀ : Cut n) (vs : List (Fin n)) (i t : ℕ) :
    cutAt (cutAt σ₀ vs i) (vs.drop i) t = cutAt σ₀ vs (i + t) := by
  unfold cutAt
  rw [List.take_add, List.foldl_append]

lemma cutAt_take (σ₀ : Cut n) (vs : List (Fin n)) {b t : ℕ} (h : t ≤ b) :
    cutAt σ₀ (vs.take b) t = cutAt σ₀ vs t := by
  unfold cutAt
  rw [List.take_take, Nat.min_eq_left h]

/-- The gain `Δ_{i+1} = F_w(σ_{i+1}) - F_w(σ_i)` of the move at (0-based) position `i`. -/
def gain (w : G.edgeSet → ℝ) (σ₀ : Cut n) (vs : List (Fin n)) (i : ℕ) : ℝ :=
  cutWeight G w (cutAt σ₀ vs (i + 1)) - cutWeight G w (cutAt σ₀ vs i)

/-- Every move of `vs` (from `σ₀`) strictly increases the cut weight. -/
def Improving (w : G.edgeSet → ℝ) (σ₀ : Cut n) (vs : List (Fin n)) : Prop :=
  ∀ i < vs.length, 0 < gain G w σ₀ vs i

/-- Gains telescope. -/
lemma sum_gain (w : G.edgeSet → ℝ) (σ₀ : Cut n) (vs : List (Fin n)) (k : ℕ) :
    ∑ i ∈ Finset.range k, gain G w σ₀ vs i =
      cutWeight G w (cutAt σ₀ vs k) - cutWeight G w σ₀ := by
  unfold gain
  rw [Finset.sum_range_sub (fun i => cutWeight G w (cutAt σ₀ vs i)), cutAt_zero]

/-- A gain is the inner product of the weights with the change of cut indicators. -/
lemma gain_eq (w : G.edgeSet → ℝ) (σ₀ : Cut n) (vs : List (Fin n)) (i : ℕ) :
    gain G w σ₀ vs i = ∑ e : G.edgeSet,
      ((cutInd (cutAt σ₀ vs (i + 1)) e.1 - cutInd (cutAt σ₀ vs i) e.1 : ℤ) : ℝ) * w e := by
  unfold gain cutWeight
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  push_cast; ring

end FlipNCP
