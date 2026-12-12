import FlipNCP.Hardness.Size
import FlipNCP.PBounds.Deterministic

/-!
# Exponential runs survive smoothing with exponential `φ`
(paper: `prop:exp-runs`)

The counter `D(N,1)` of the paper (`lem:counter`) (`4N` vertices, integer weights of absolute value
`≤ 9^N`) has an improving run of `2^{N+1} - 2` moves. Scaled to `[-1,1]` its weights lie on a
grid of mesh `≥ 1/(2·9^N)`, so the run survives every perturbation of `ℓ¹` size `< 1/(2·9^N)`.

* `cutWeights_grid`: the weights of `Bridge.lean` are integer multiples of `1/(2·max(W,1))`.
* `counter_P`: `P(G_D, w_D, 2^{N+1} - 2)` for the counter relabelled to `Fin (4N)`.
* `counter_P_of_close`: `P(G_D, w, 2^{N+1} - 2)` for every `w` with
  `|w_e - w_D(e)| · 2 · 9^N · m < 1` for all edges `e`.
* `ae_counter_P`: hence `Pr[P(G_D, W, 2^{N+1} - 2)] = 1` for every random weighting that stays
  this close to `w_D` almost surely, e.g. independent weights, each uniform on an interval of
  length `1/(2·9^N·m)` inside `[-1,1]` that contains `w_D(e)`; these have density
  `φ = 2·9^N·m`. (The existence of such a weighting is not formalized.)
-/

open Classical Finset MeasureTheory

noncomputable section

namespace FlipNCP.Hardness

open Counter Lock

variable {n : ℕ}

/-- The weights `w_F` are integer multiples of `1/(2·max(W,1))`. -/
lemma cutWeights_grid (F : Field (Fin n)) (e : (cutGraph F).edgeSet) :
    ∃ k : ℤ, cutWeights F e = k * (1 / (2 * ((max (maxW F) 1 : ℕ) : ℝ))) := by
  obtain ⟨z, hz⟩ := e
  induction z using Sym2.ind with
  | _ u v =>
    simp only [cutWeights, Sym2.lift_mk, wf]
    rcases Nat.eq_zero_or_pos (maxW F) with h0 | hpos
    · exact ⟨0, by simp [h0]⟩
    · refine ⟨-(F.J u v + F.J v u), ?_⟩
      rw [max_eq_left hpos]; push_cast; ring

lemma maxW_le {F : Field (Fin n)} {X : ℕ} (h : ∀ u v, |F.J u v| ≤ (X : ℤ)) : maxW F ≤ X :=
  Finset.sup_le fun p _ => by
    have := h p.1 p.2
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this

/-- The counter `D(N,1)` on `Fin (4N)`. -/
abbrev counterFin (N : ℕ) (e : CV N ≃ Fin (4 * N)) : Field (Fin (4 * N)) :=
  (counter N).relabel e

lemma maxW_counterFin_le (N : ℕ) (e : CV N ≃ Fin (4 * N)) : maxW (counterFin N e) ≤ 9 ^ N :=
  maxW_le fun u v => by
    have := (counter_wb N).1 (e.symm u) (e.symm v)
    simpa [counterFin, Field.relabel] using this

/-- The counter has an improving run of `2^{N+1} - 2` moves. -/
theorem counter_P (N : ℕ) (e : CV N ≃ Fin (4 * N)) :
    FlipNCP.P (cutGraph (counterFin N e)) (cutWeights (counterFin N e)) (2 ^ (N + 1) - 2) := by
  rw [← bridge_equiv e (counter N) (counter_wf N) (counter_isCut N)]
  have h1 := counter_lower N
  have h2 := lamFrom_le_lam ((counter N).bounded (counter_wf N)) t0
  omega

/-- **Exponential runs under small perturbations.** Every weighting `w` of the counter graph
with `|w_e - w_D(e)| · 2 · 9^N · m < 1` for all edges `e` has an improving run of
`2^{N+1} - 2` moves, on `4N` vertices. -/
theorem counter_P_of_close (N : ℕ) (e : CV N ≃ Fin (4 * N))
    (w : (cutGraph (counterFin N e)).edgeSet → ℝ)
    (hclose : ∀ ed, |w ed - cutWeights (counterFin N e) ed| *
      (2 * 9 ^ N * (FlipNCP.numEdges (cutGraph (counterFin N e)) : ℝ)) < 1) :
    FlipNCP.P (cutGraph (counterFin N e)) w (2 ^ (N + 1) - 2) := by
  set M : ℕ := max (maxW (counterFin N e)) 1 with hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast le_max_right _ _
  have hM9 : (M : ℝ) ≤ 9 ^ N := by
    have : M ≤ 9 ^ N := max_le (maxW_counterFin_le N e) (Nat.one_le_pow _ _ (by norm_num))
    exact_mod_cast this
  have hu : (0 : ℝ) < 1 / (2 * (M : ℝ)) := by positivity
  refine FlipNCP.P.of_close hu (cutWeights_grid (counterFin N e)) ?_ (counter_P N e)
  have h9 : (0 : ℝ) < 2 * 9 ^ N := by positivity
  have hle : 1 / (2 * (9 : ℝ) ^ N) ≤ 1 / (2 * (M : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  rcases (univ : Finset (cutGraph (counterFin N e)).edgeSet).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Finset.sum_empty]; exact hu
  · have hm : (0 : ℝ) < (FlipNCP.numEdges (cutGraph (counterFin N e)) : ℝ) := by
      have : 0 < FlipNCP.numEdges (cutGraph (counterFin N e)) := Finset.card_pos.mpr hne
      exact_mod_cast this
    have hlt : ∑ ed : (cutGraph (counterFin N e)).edgeSet, |w ed - cutWeights (counterFin N e) ed| <
        ∑ _ed : (cutGraph (counterFin N e)).edgeSet,
          1 / (2 * (9 : ℝ) ^ N * (FlipNCP.numEdges (cutGraph (counterFin N e)) : ℝ)) := by
      refine Finset.sum_lt_sum_of_nonempty hne fun ed _ => ?_
      rw [lt_div_iff₀ (by positivity)]
      exact hclose ed
    refine hlt.trans_le (le_trans (le_of_eq ?_) hle)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp

/-- `Pr[P(G_D, W, 2^{N+1} - 2)] = 1` for random weights that stay within `1/(2·9^N·m)` of the
counter weights almost surely. -/
theorem ae_counter_P (N : ℕ) (e : CV N ≃ Fin (4 * N)) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : (cutGraph (counterFin N e)).edgeSet → Ω → ℝ)
    (hclose : ∀ᵐ ω ∂μ, ∀ ed, |W ed ω - cutWeights (counterFin N e) ed| *
      (2 * 9 ^ N * (FlipNCP.numEdges (cutGraph (counterFin N e)) : ℝ)) < 1) :
    ∀ᵐ ω ∂μ, FlipNCP.P (cutGraph (counterFin N e)) (fun ed => W ed ω) (2 ^ (N + 1) - 2) :=
  hclose.mono fun _ hω => counter_P_of_close N e _ hω

end FlipNCP.Hardness
