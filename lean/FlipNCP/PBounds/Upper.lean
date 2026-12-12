import FlipNCP.AntiConcentration
import FlipNCP.PBounds.Deterministic

/-!
# Upper bounds on `Pr[P]` for smoothed weights (paper: `cor:P-rare`, `prop:quant`, `prop:tail`)

`completeness` (`P ⊆ Q` at the threshold) and the soundness bounds on `Pr[Q]` combine to bounds
on `Pr[P(G, W, T)]` for every `T ≥ threshold G ε`. Weights are independent with densities `≤ φ`
and lie in `[-1,1]` almost surely. The rank lemma of Chen et al. stays an explicit hypothesis.

* `prob_P_le_prob_Q`: `Pr[P(T)] ≤ Pr[Q(ε)]` for `T ≥ threshold G ε`.
* `prob_P_le`: `Pr[P(T)] ≤ ∑_{ℓ=1}^{5n} (4n)^ℓ (φε)^{aℓ/√log n}` for `T ≥ threshold G ε`,
  `φ ε ≤ 1`. This is a tail bound in `T`: a larger `T` allows a smaller `ε`.
* `prob_P_le_geom`: with `ε = tolerance n φ C`: `Pr[P(T)] ≤ ∑_{ℓ=1}^{5n} (4 n^{1-aC})^ℓ`.
* `prob_P_tendsto_zero`: if `aC > 1` then `Pr[P(T)] → 0` uniformly, for every
  `T ≥ threshold G (tolerance n φ C) = 5n(⌊2mφ n^{C√log n}⌋ + 1)`.
-/

open Classical MeasureTheory ProbabilityTheory

noncomputable section

namespace FlipNCP

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- `Pr[P(G,W,T)] ≤ Pr[Q(G,W,ε)]` for every `T ≥ threshold G ε`, when the weights lie in
`[-1,1]` almost surely. -/
theorem prob_P_le_prob_Q {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : G.edgeSet → Ω → ℝ) (hW : ∀ᵐ ω ∂μ, ∀ e, W e ω ∈ Set.Icc (-1 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) {T : ℕ} (hT : threshold G ε ≤ T) :
    μ {ω | P G (fun e => W e ω) T} ≤ μ {ω | Q G (fun e => W e ω) ε} :=
  measure_mono_ae (hW.mono fun _ hω hP => completeness G _ hω hε (P.mono hP hT))

/-- **Tail bound for `P`** (from `eq:series` and completeness): for every `ε > 0`
with `φ ε ≤ 1` and every `T ≥ 5n(⌊2m/ε⌋ + 1)`,
`Pr[P(G,W,T)] ≤ ∑_{ℓ=1}^{5n} (4n)^ℓ (φε)^{aℓ/√log n}`. -/
theorem prob_P_le {a : ℝ} (hRank : RankLemma a) (hn : 2 ≤ n)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : G.edgeSet → Ω → ℝ) {φ : ℝ} (hφ : 0 < φ) (hmeas : ∀ e, Measurable (W e))
    (hind : iIndepFun W μ) (hdens : ∀ e, μ.map (W e) ≤ ENNReal.ofReal φ • volume)
    (hW : ∀ᵐ ω ∂μ, ∀ e, W e ω ∈ Set.Icc (-1 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) (hφε : φ * ε ≤ 1) {T : ℕ} (hT : threshold G ε ≤ T) :
    μ {ω | P G (fun e => W e ω) T} ≤
      ENNReal.ofReal (∑ ℓ ∈ Finset.Icc 1 (5 * n),
        (4 * n : ℝ) ^ ℓ * (φ * ε) ^ (a * ℓ / Real.sqrt (Real.log n))) :=
  (prob_P_le_prob_Q G μ W hW hε hT).trans
    (prob_Q_le G antiConcentration hRank hn μ W hφ hmeas hind hdens hε hφε)

/-- With the tolerance `ε` of `sec:prelim-PQ`: `Pr[P(G,W,T)] ≤ ∑_{ℓ=1}^{5n} (4 n^{1-aC})^ℓ` for every
`T ≥ threshold G (tolerance n φ C)`. -/
theorem prob_P_le_geom {a : ℝ} (hRank : RankLemma a) (hn : 2 ≤ n) {C : ℝ} (hC : 0 ≤ C)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : G.edgeSet → Ω → ℝ) {φ : ℝ} (hφ : 0 < φ) (hmeas : ∀ e, Measurable (W e))
    (hind : iIndepFun W μ) (hdens : ∀ e, μ.map (W e) ≤ ENNReal.ofReal φ • volume)
    (hW : ∀ᵐ ω ∂μ, ∀ e, W e ω ∈ Set.Icc (-1 : ℝ) 1)
    {T : ℕ} (hT : threshold G (tolerance n φ C) ≤ T) :
    μ {ω | P G (fun e => W e ω) T} ≤
      ENNReal.ofReal (∑ ℓ ∈ Finset.Icc 1 (5 * n), (4 * (n : ℝ) ^ (1 - a * C)) ^ ℓ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hε : 0 < tolerance n φ C := by
    unfold tolerance; have := Real.rpow_pos_of_pos hn0 (C * Real.sqrt (Real.log n)); positivity
  exact (prob_P_le_prob_Q G μ W hW hε hT).trans
    (prob_Q_le_geom G antiConcentration hRank hn hC μ W hφ hmeas hind hdens)

/-- **Upper bound on `Pr[P]`** (Chen et al., Theorem 1.1, in the paper's form). Assume the rank
lemma with constant `a > 0` and let `aC > 1`. Then for every `δ > 0` there is `N` such that for
all `n ≥ N`, all graphs `G` on `n` vertices, all `φ > 0`, all independent weights with densities
`≤ φ` and values in `[-1,1]`, and all `T ≥ 5n(⌊2m/ε⌋ + 1)` with `ε = 1/(φ n^{C√log n})`:
`Pr[P(G,W,T)] ≤ δ`. -/
theorem prob_P_tendsto_zero {a : ℝ} (ha : 0 < a) (hRank : RankLemma a)
    {C : ℝ} (hC : 1 < a * C) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n)) (Ω : Type) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (W : G.edgeSet → Ω → ℝ) (φ : ℝ), 0 < φ →
      (∀ e, Measurable (W e)) → iIndepFun W μ →
      (∀ e, μ.map (W e) ≤ ENNReal.ofReal φ • volume) →
      (∀ᵐ ω ∂μ, ∀ e, W e ω ∈ Set.Icc (-1 : ℝ) 1) →
      ∀ T, threshold G (tolerance n φ C) ≤ T →
        μ {ω | P G (fun e => W e ω) T} ≤ ENNReal.ofReal δ := by
  obtain ⟨N, hN⟩ := soundness_of_rankLemma ha hRank hC δ hδ
  refine ⟨max N 1, fun n hn G Ω _ μ _ W φ hφ hmeas hind hdens hW T hT => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hε : 0 < tolerance n φ C := by
    unfold tolerance; have := Real.rpow_pos_of_pos hn0 (C * Real.sqrt (Real.log n)); positivity
  exact (prob_P_le_prob_Q G μ W hW hε hT).trans
    (hN n (le_trans (le_max_left _ _) hn) G Ω μ W φ hφ hmeas hind hdens)

/-- The threshold at the tolerance `ε` of `sec:prelim-PQ`, written out:
`T = 5n (⌊2 m φ n^{C√log n}⌋ + 1)`. -/
lemma threshold_tolerance (φ C : ℝ) :
    threshold G (tolerance n φ C) =
      5 * n * (⌊2 * (numEdges G : ℝ) * (φ * (n : ℝ) ^ (C * Real.sqrt (Real.log n)))⌋₊ + 1) := by
  unfold threshold thresholdLen blockLen tolerance
  rw [div_div_eq_mul_div, div_one]

end FlipNCP
