import FlipNCP.Soundness

/-!
# Anti-concentration (Chen et al. Lemma 2.1; paper: `lem:anticonc`)

We prove `FlipNCP.AntiConcentration`: for independent real weights `W_i` (`i ∈ ι`) with laws
`≤ φ · Lebesgue`, and linearly independent integer vectors `r_t` (`t ∈ κ`),
`P[∀ t, ⟨r_t, W⟩ ∈ [0, ε]] ≤ (φ ε)^{|κ|}`.

Proof (as in the paper's proof of `rem:shifted`): pick `|κ|` coordinates `S` on which the integer matrix `(r_t s)` is a
nonsingular square minor. By independence the law of `W` is a product measure; split it as
(coordinates in `S`) × (the rest), and apply Fubini over the rest. For fixed values `y` of the
other coordinates, the remaining condition says that an invertible linear map sends `x ∈ ℝ^S`
into a box of side `ε`. That set has Lebesgue measure `ε^k / |det| ≤ ε^k`, since the integer
determinant is nonzero. Its probability is at most `φ^k` times that, since the product of laws
`≤ φ λ` is `≤ φ^k λ^k`.
-/

open Classical MeasureTheory ProbabilityTheory

noncomputable section

namespace FlipNCP

/-! ### Product measures are monotone in the factors -/

lemma pi_le_pi {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {ν ν' : ∀ i, Measure (α i)} (h : ∀ i, ν i ≤ ν' i) {s : Set (∀ i, α i)}
    (hs : MeasurableSet s) : Measure.pi ν s ≤ Measure.pi ν' s := by
  rw [Measure.pi_def, Measure.pi_def, toMeasure_apply _ _ hs,
    toMeasure_apply _ _ hs]
  suffices (OuterMeasure.pi fun i => (ν i).toOuterMeasure) ≤
      OuterMeasure.pi fun i => (ν' i).toOuterMeasure from this s
  unfold OuterMeasure.pi
  rw [OuterMeasure.le_boundedBy]
  intro t
  refine (OuterMeasure.boundedBy_le t).trans ?_
  exact Finset.prod_le_prod fun i _ => Measure.le_iff'.mp (h i) _

lemma pi_smul_volume {κ : Type*} [Fintype κ] (c : NNReal) :
    Measure.pi (fun _ : κ => c • (volume : Measure ℝ)) =
      ((c : ENNReal) ^ Fintype.card κ) • volume := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, volume_pi_pi, smul_eq_mul]
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]

/-! ### A nonsingular square minor -/

/-- Linearly independent rows `r_t` (`t ∈ κ`) admit `|κ|` columns `g : κ → ι` on which the
square minor `(r_t (g t'))` is nonsingular. -/
lemma exists_square_minor {ι κ : Type*} [Fintype ι] [Fintype κ] (r : κ → ι → ℤ)
    (hr : LinearIndependent ℝ (fun t i => (r t i : ℝ))) :
    ∃ g : κ → ι, Function.Injective g ∧
      (Matrix.of fun t t' => (r t (g t') : ℝ)).det ≠ 0 := by
  let M : Matrix κ ι ℝ := Matrix.of fun t i => (r t i : ℝ)
  obtain ⟨ι', f, hf, hspan, hli⟩ := exists_linearIndependent' ℝ M.col
  have : Finite ι' := Finite.of_injective f hf
  let _ : Fintype ι' := Fintype.ofFinite ι'
  have hcard : Fintype.card ι' = Fintype.card κ := by
    have h1 : Fintype.card ι' = M.rank := by
      rw [Matrix.rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli]
    have h2 : M.rank = Fintype.card κ := by
      rw [Matrix.rank_eq_finrank_span_row]
      exact finrank_span_eq_card hr
    rw [h1, h2]
  let e : κ ≃ ι' := Fintype.equivOfCardEq hcard.symm
  refine ⟨f ∘ e, hf.comp e.injective, ?_⟩
  have hcol : LinearIndependent ℝ (Matrix.of fun t t' => (r t ((f ∘ e) t') : ℝ)).col := by
    have : (Matrix.of fun t t' => (r t ((f ∘ e) t') : ℝ)).col = (M.col ∘ f) ∘ e := by
      funext t' t; rfl
    rw [this]
    exact hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp hcol)).ne_zero

/-! ### One slice -/

/-- The slice bound: with `|κ|` coordinates whose laws are `≤ φ λ`, an affine image under a
nonsingular integer matrix lands in a box of side `ε` with probability `≤ (φ ε)^{|κ|}`. -/
lemma slice_le {κ σ : Type*} [Fintype κ] [Fintype σ] [DecidableEq σ] (ρ : σ ≃ κ) (N : Matrix σ σ ℤ)
    (hN : N.det ≠ 0) (ν : σ → Measure ℝ) [∀ s, SigmaFinite (ν s)] {φ : ℝ} (hφ : 0 ≤ φ)
    (hν : ∀ s, ν s ≤ ENNReal.ofReal φ • volume) {ε : ℝ} (hε : 0 < ε) (c : κ → ℝ) :
    Measure.pi ν {x | ∀ t, ∑ s, (N (ρ.symm t) s : ℝ) * x s + c t ∈ Set.Icc 0 ε} ≤
      ENNReal.ofReal ((φ * ε) ^ Fintype.card κ) := by
  let Nr : Matrix σ σ ℝ := N.map (Int.cast : ℤ → ℝ)
  have hdet : Nr.det = (N.det : ℝ) := by
    rw [show Nr = (Int.castRingHom ℝ).mapMatrix N from rfl, ← RingHom.map_det]; rfl
  have hdet0 : LinearMap.det (Matrix.toLin' Nr) ≠ 0 := by
    rw [LinearMap.det_toLin', hdet]; exact_mod_cast hN
  let a : σ → ℝ := fun s => - c (ρ s)
  let b : σ → ℝ := fun s => ε - c (ρ s)
  have hX : {x : σ → ℝ | ∀ t, ∑ s, (N (ρ.symm t) s : ℝ) * x s + c t ∈ Set.Icc 0 ε} =
      Matrix.toLin' Nr ⁻¹' Set.Icc a b := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Nr, Matrix.map_apply, a, b]
    rw [ρ.symm.forall_congr_left]
    constructor
    · intro h
      exact ⟨fun s => by have := (h s).1; simp at this ⊢; linarith,
        fun s => by have := (h s).2; simp at this ⊢; linarith⟩
    · rintro ⟨h1, h2⟩ s
      have := h1 s; have := h2 s
      simp at *
      constructor <;> linarith
  have hmeas : MeasurableSet (Matrix.toLin' Nr ⁻¹' Set.Icc a b) :=
    measurableSet_Icc.preimage (LinearMap.continuous_of_finiteDimensional _).measurable
  have hcardσ : Fintype.card σ = Fintype.card κ := Fintype.card_congr ρ
  rw [hX]
  calc Measure.pi ν (Matrix.toLin' Nr ⁻¹' Set.Icc a b)
      ≤ Measure.pi (fun _ : σ => φ.toNNReal • (volume : Measure ℝ))
          (Matrix.toLin' Nr ⁻¹' Set.Icc a b) := pi_le_pi (fun s => hν s) hmeas
    _ = (φ.toNNReal : ENNReal) ^ Fintype.card σ *
          (ENNReal.ofReal |(LinearMap.det (Matrix.toLin' Nr))⁻¹| *
            ENNReal.ofReal ε ^ Fintype.card σ) := by
        rw [pi_smul_volume, Measure.smul_apply, smul_eq_mul,
          MeasureTheory.Measure.addHaar_preimage_linearMap _ hdet0, Real.volume_Icc_pi]
        simp [a, b]
    _ ≤ (φ.toNNReal : ENNReal) ^ Fintype.card σ * (1 * ENNReal.ofReal ε ^ Fintype.card σ) := by
        gcongr
        rw [ENNReal.ofReal_le_one, LinearMap.det_toLin', hdet, abs_inv]
        apply inv_le_one_of_one_le₀
        exact_mod_cast Int.one_le_abs hN
    _ = ENNReal.ofReal ((φ * ε) ^ Fintype.card κ) := by
        rw [one_mul, ← hcardσ, mul_pow, ENNReal.ofReal_mul (pow_nonneg hφ _),
          ENNReal.ofReal_pow hφ, ENNReal.ofReal_pow hε.le]
        rfl

/-! ### Assembly -/

/-- Fubini step: given coordinates `p` carrying a nonsingular integer minor `N` of `r`. -/
lemma prob_le_of_minor {ι κ : Type} [Fintype ι] [Fintype κ] (p : ι → Prop) [DecidablePred p]
    (ρ : {i // p i} ≃ κ) (r : κ → ι → ℤ) (N : Matrix {i // p i} {i // p i} ℤ)
    (hN : N.det ≠ 0) (hNr : ∀ t (s : {i // p i}), N (ρ.symm t) s = r t s.1)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ι → Ω → ℝ) {φ : ℝ} (hφ : 0 < φ) (hmeas : ∀ i, Measurable (W i))
    (hind : iIndepFun W μ) (hdens : ∀ i, μ.map (W i) ≤ ENNReal.ofReal φ • volume)
    {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ∀ t, ∑ i, (r t i : ℝ) * W i ω ∈ Set.Icc 0 ε} ≤
      ENNReal.ofReal ((φ * ε) ^ Fintype.card κ) := by
  -- the law of `W` is the product of the marginals
  let ν : ι → Measure ℝ := fun i => μ.map (W i)
  have hprob : ∀ i, IsProbabilityMeasure (ν i) :=
    fun i => inferInstance
  let Wv : Ω → ι → ℝ := fun ω i => W i ω
  have hWv : Measurable Wv := measurable_pi_iff.mpr hmeas
  let A : Set (ι → ℝ) := {w | ∀ t, ∑ i, (r t i : ℝ) * w i ∈ Set.Icc 0 ε}
  have hA : MeasurableSet A := by
    have : IsClosed A := by
      simp only [A, Set.ofPred_forall]
      exact isClosed_iInter fun t => isClosed_Icc.preimage (by fun_prop)
    exact this.measurableSet
  have hlaw : μ.map Wv = Measure.pi ν :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hmeas i).aemeasurable)).mp hind
  have step1 : μ {ω | ∀ t, ∑ i, (r t i : ℝ) * W i ω ∈ Set.Icc 0 ε} = Measure.pi ν A := by
    rw [← hlaw, Measure.map_apply hWv hA]; rfl
  rw [step1]
  -- split coordinates into `p` and `¬ p`, then Fubini over the `¬ p` part
  have hmp := MeasurePreserving.symm _ (measurePreserving_piEquivPiSubtypeProd ν p)
  rw [← hmp.measure_preimage hA.nullMeasurableSet,
    Measure.prod_apply_symm (hA.preimage hmp.measurable)]
  have hslice : ∀ y : {i // ¬ p i} → ℝ, Measure.pi (fun s : {i // p i} => ν s.1)
      ((fun x => (x, y)) ⁻¹' ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) p).symm ⁻¹' A))
      ≤ ENNReal.ofReal ((φ * ε) ^ Fintype.card κ) := by
    intro y
    let c : κ → ℝ := fun t => ∑ s : {i // ¬ p i}, (r t s.1 : ℝ) * y s
    refine (measure_mono ?_).trans
      (slice_le ρ N hN (fun s => ν s.1) hφ.le (fun s => hdens s.1) hε c)
    intro x hx t
    have hx' := hx t
    rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, ← Fintype.sum_subtype_add_sum_subtype p]
      at hx'
    have e1 : ∀ s : {i // p i},
        (if h : p s.1 then x ⟨s.1, h⟩ else y ⟨s.1, h⟩) = x s := fun s => by simp [s.2]
    have e2 : ∀ s : {i // ¬ p i},
        (if h : p s.1 then x ⟨s.1, h⟩ else y ⟨s.1, h⟩) = y s := fun s => by simp [s.2]
    simp only [e1, e2] at hx'
    simpa [hNr, c] using hx'
  calc _ ≤ ∫⁻ _y, ENNReal.ofReal ((φ * ε) ^ Fintype.card κ)
        ∂(Measure.pi fun s : {i // ¬ p i} => ν s.1) := lintegral_mono hslice
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- **Anti-concentration (Chen et al. Lemma 2.1), proved.** -/
theorem antiConcentration : AntiConcentration := by
  intro ι _ Ω _ μ _ W φ hφ hmeas hind hdens κ _ r hr ε hε
  obtain ⟨g, hg, hdet⟩ := exists_square_minor r hr
  let ρ : {i // ∃ k, g k = i} ≃ κ := (Equiv.ofInjective g hg).symm
  have hgρ : ∀ s : {i // ∃ k, g k = i}, g (ρ s) = s.1 :=
    fun s => Equiv.apply_ofInjective_symm hg s
  let N : Matrix {i // ∃ k, g k = i} {i // ∃ k, g k = i} ℤ := fun s' s => r (ρ s') s.1
  have hN : N.det ≠ 0 := by
    have hsub : (Int.castRingHom ℝ).mapMatrix N =
        (Matrix.of fun t t' => (r t (g t') : ℝ)).submatrix ρ ρ := by
      ext s' s; simp [N, hgρ]; rfl
    intro h0
    apply hdet
    rw [← Matrix.det_submatrix_equiv_self ρ, ← hsub, ← RingHom.map_det, h0, map_zero]
  exact prob_le_of_minor _ ρ r N hN (fun t s => by simp [N]) μ W hφ hmeas hind hdens hε

/-! ### Soundness with only the rank lemma assumed -/

/-- **Statistical soundness** (paper: `thm:ncp`(ii)), assuming only Chen et al.'s rank lemma
(anti-concentration is now proved). -/
theorem soundness_of_rankLemma {a : ℝ} (ha : 0 < a) (hRank : RankLemma a)
    {C : ℝ} (hC : 1 < a * C) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (G : SimpleGraph (Fin n)) (Ω : Type) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (W : G.edgeSet → Ω → ℝ) (φ : ℝ), 0 < φ →
      (∀ e, Measurable (W e)) → iIndepFun W μ →
      (∀ e, μ.map (W e) ≤ ENNReal.ofReal φ • volume) →
      μ {ω | Q G (fun e => W e ω) (tolerance n φ C)} ≤ ENNReal.ofReal δ :=
  soundness antiConcentration ha hRank hC δ hδ

end FlipNCP
