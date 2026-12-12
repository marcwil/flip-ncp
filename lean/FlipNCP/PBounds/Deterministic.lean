import FlipNCP.Certificate

/-!
# Deterministic bounds on `P` (paper: `prop:worst`, `prop:poly-weights`)

Bounds on the length of improving runs that hold for every weighting, or for every weighting on
a grid. Each one gives `Pr[P] = 0` above an explicit `T`.

* `P_zero`, `P.mono`: `P(G,w,0)` holds, and `P` is antitone in `T`.
* `Improving.two_mul_length_succ_le`, `not_P_of_two_pow_le`: an improving run never repeats a
  cut weight and `F_w(σ) = F_w(¬σ)`, so it has at most `2^{n-1} - 1` moves. Hence `¬P(G,w,T)`
  for `T ≥ 2^{n-1}`.
* `cutWeight_sub_le`: `F_w(σ') - F_w(σ) ≤ ∑_e |w_e|` (the paper mostly uses the weaker `2m`).
* `Improving.length_mul_le`: if every gain is `≥ g` then `len · g ≤ ∑_e |w_e|`.
* `not_P_of_grid`: if every weight is an integer multiple of `u > 0` and `∑_e |w_e| < T u`,
  then `¬P(G,w,T)` (the pseudo-polynomial bound, paper `prop:poly-weights`; `app:finite-bit` uses it for
  dyadic weights).
* `Improving.of_close`, `P.of_close`: runs of a grid weighting survive every perturbation with
  `∑_e |w_e - w⁰_e| < u`.
-/

open Classical

noncomputable section

namespace FlipNCP

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-! ### Monotonicity -/

lemma P_zero (w : G.edgeSet → ℝ) : P G w 0 :=
  ⟨fun _ => false, [], le_rfl, fun i hi => absurd hi (by simp)⟩

/-- `P` is antitone in `T`. -/
lemma P.mono {w : G.edgeSet → ℝ} {T T' : ℕ} (h : P G w T) (hT : T' ≤ T) : P G w T' := by
  obtain ⟨σ, vs, hl, hi⟩ := h
  exact ⟨σ, vs, hT.trans hl, hi⟩

/-! ### Runs never repeat a cut weight -/

lemma Improving.cutWeight_lt {w : G.edgeSet → ℝ} {σ₀ : Cut n} {vs : List (Fin n)}
    (h : Improving G w σ₀ vs) {i j : ℕ} (hij : i < j) (hj : j ≤ vs.length) :
    cutWeight G w (cutAt σ₀ vs i) < cutWeight G w (cutAt σ₀ vs j) := by
  induction j, hij using Nat.le_induction with
  | base => have := h i hj; unfold gain at this; linarith
  | succ k hk ih =>
    have h1 := ih (by omega)
    have h2 := h k hj
    unfold gain at h2; linarith

/-- The complementary cut. -/
def compl (σ : Cut n) : Cut n := fun v => !σ v

lemma cutInd_compl (σ : Cut n) (z : Sym2 (Fin n)) : cutInd (compl σ) z = cutInd σ z := by
  induction z using Sym2.ind with
  | _ u v =>
    have : ((!σ u) ≠ !σ v) ↔ σ u ≠ σ v := by cases σ u <;> cases σ v <;> simp
    simp only [cutInd_mk, compl, this]

/-- `F_w(¬σ) = F_w(σ)`. -/
lemma cutWeight_compl (w : G.edgeSet → ℝ) (σ : Cut n) :
    cutWeight G w (compl σ) = cutWeight G w σ := by
  unfold cutWeight; simp only [cutInd_compl]

/-- An improving run on `n ≥ 1` vertices has at most `2^{n-1} - 1` moves:
`2 (len + 1) ≤ 2^n`. -/
theorem Improving.two_mul_length_succ_le (hn : 0 < n) {w : G.edgeSet → ℝ} {σ₀ : Cut n}
    {vs : List (Fin n)} (h : Improving G w σ₀ vs) : 2 * (vs.length + 1) ≤ 2 ^ n := by
  let f : Fin (vs.length + 1) × Bool → Cut n :=
    fun p => if p.2 then compl (cutAt σ₀ vs p.1) else cutAt σ₀ vs p.1
  have hF : ∀ p, cutWeight G w (f p) = cutWeight G w (cutAt σ₀ vs p.1) := by
    rintro ⟨i, b⟩; cases b <;> simp [f, cutWeight_compl]
  have hne : ∀ σ : Cut n, compl σ ≠ σ := fun σ hσ => by
    have := congrFun hσ ⟨0, hn⟩; simp [compl] at this
  have hinj : Function.Injective f := by
    rintro ⟨i, b⟩ ⟨j, c⟩ hij
    have hw : cutWeight G w (cutAt σ₀ vs i) = cutWeight G w (cutAt σ₀ vs j) := by
      rw [← hF (i, b), ← hF (j, c), hij]
    have hij' : i = j := by
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · exact absurd hw (h.cutWeight_lt hlt (Nat.lt_succ_iff.mp j.2)).ne
      · exact Fin.ext heq
      · exact absurd hw (h.cutWeight_lt hgt (Nat.lt_succ_iff.mp i.2)).ne'
    subst hij'
    cases b <;> cases c <;> simp_all [f]
    exact hne _ hij.symm
  have := Fintype.card_le_of_injective f hinj
  simpa [Nat.mul_comm] using this

/-- `Pr[P] = 0` trivially: `¬P(G,w,T)` whenever `2^n ≤ 2T` (i.e. `T ≥ 2^{n-1}`), for every
weighting. -/
theorem not_P_of_two_pow_le (w : G.edgeSet → ℝ) {T : ℕ} (hT : 2 ^ n ≤ 2 * T) :
    ¬ P G w T := by
  rintro ⟨σ₀, vs, hl, h⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : vs = [] := by
      cases vs with
      | nil => rfl
      | cons v _ => exact v.elim0
    subst this; simp at hl; subst hl; simp at hT
  · have := h.two_mul_length_succ_le hn
    omega

/-! ### The total gain of a run is at most `∑ |w_e|` -/

lemma cutInd_eq_zero_or_one (σ : Cut n) (z : Sym2 (Fin n)) : cutInd σ z = 0 ∨ cutInd σ z = 1 := by
  induction z using Sym2.ind with
  | _ u v => simp only [cutInd_mk]; split_ifs <;> simp

/-- The coefficient of an edge in the difference of two cut weights is `-1`, `0` or `1`. -/
lemma abs_cutInd_sub_le (σ σ' : Cut n) (z : Sym2 (Fin n)) :
    |((cutInd σ' z - cutInd σ z : ℤ) : ℝ)| ≤ 1 := by
  rcases cutInd_eq_zero_or_one σ z with h | h <;> rcases cutInd_eq_zero_or_one σ' z with h' | h' <;>
    simp [h, h']

/-- `F_w(σ') - F_w(σ) ≤ ∑_e |w_e|`. -/
lemma cutWeight_sub_le (w : G.edgeSet → ℝ) (σ σ' : Cut n) :
    cutWeight G w σ' - cutWeight G w σ ≤ ∑ e : G.edgeSet, |w e| := by
  unfold cutWeight
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  have h := abs_cutInd_sub_le σ σ' e.1
  have : w e * (cutInd σ' e.1 : ℝ) - w e * (cutInd σ e.1 : ℝ) =
      w e * ((cutInd σ' e.1 - cutInd σ e.1 : ℤ) : ℝ) := by push_cast; ring
  rw [this]
  calc _ ≤ |w e * ((cutInd σ' e.1 - cutInd σ e.1 : ℤ) : ℝ)| := le_abs_self _
    _ = |w e| * |((cutInd σ' e.1 - cutInd σ e.1 : ℤ) : ℝ)| := abs_mul _ _
    _ ≤ |w e| * 1 := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = |w e| := mul_one _

/-- If every gain of an improving run is at least `g`, then `len · g ≤ ∑_e |w_e|`. -/
theorem length_mul_le {w : G.edgeSet → ℝ} {σ₀ : Cut n} {vs : List (Fin n)} {g : ℝ}
    (hg : ∀ i < vs.length, g ≤ gain G w σ₀ vs i) :
    (vs.length : ℝ) * g ≤ ∑ e : G.edgeSet, |w e| := by
  have h1 : (vs.length : ℝ) * g ≤ ∑ i ∈ Finset.range vs.length, gain G w σ₀ vs i := by
    have := Finset.card_nsmul_le_sum (Finset.range vs.length) (fun i => gain G w σ₀ vs i) g
      (fun i hi => hg i (Finset.mem_range.mp hi))
    simpa using this
  rw [sum_gain] at h1
  exact h1.trans (cutWeight_sub_le w _ _)

/-! ### Weights on a grid -/

/-- If every weight is an integer multiple of `u`, so is every gain. -/
lemma gain_grid {w : G.edgeSet → ℝ} {u : ℝ} (hgrid : ∀ e, ∃ k : ℤ, w e = k * u) (σ₀ : Cut n)
    (vs : List (Fin n)) (i : ℕ) : ∃ k : ℤ, gain G w σ₀ vs i = k * u := by
  choose k hk using hgrid
  refine ⟨∑ e : G.edgeSet, (cutInd (cutAt σ₀ vs (i + 1)) e.1 - cutInd (cutAt σ₀ vs i) e.1) * k e,
    ?_⟩
  rw [gain_eq]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hk e]; ring

/-- On a grid of mesh `u > 0`, every positive gain is at least `u`. -/
lemma le_gain_of_grid {w : G.edgeSet → ℝ} {u : ℝ} (hu : 0 < u)
    (hgrid : ∀ e, ∃ k : ℤ, w e = k * u) {σ₀ : Cut n} {vs : List (Fin n)} {i : ℕ}
    (hpos : 0 < gain G w σ₀ vs i) : u ≤ gain G w σ₀ vs i := by
  obtain ⟨k, hk⟩ := gain_grid hgrid σ₀ vs i
  rw [hk] at hpos ⊢
  have hk0 : 0 < k := by
    by_contra hneg; push Not at hneg
    have : (k : ℝ) ≤ 0 := by exact_mod_cast hneg
    nlinarith
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  nlinarith

/-- **Pseudo-polynomial bound.** If every weight is an integer multiple of `u > 0` and
`∑_e |w_e| < T u`, then no improving run has `T` moves. -/
theorem not_P_of_grid {w : G.edgeSet → ℝ} {u : ℝ} (hu : 0 < u)
    (hgrid : ∀ e, ∃ k : ℤ, w e = k * u) {T : ℕ} (hT : ∑ e : G.edgeSet, |w e| < T * u) :
    ¬ P G w T := by
  rintro ⟨σ₀, vs, hl, h⟩
  have h1 := length_mul_le (g := u) fun i hi => le_gain_of_grid hu hgrid (h i hi)
  have h2 : (T : ℝ) * u ≤ vs.length * u :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hu.le
  linarith

/-! ### Stability under small perturbations -/

/-- Gains are 1-Lipschitz in the weights w.r.t. the `ℓ¹` norm. -/
lemma abs_gain_sub_le (w w' : G.edgeSet → ℝ) (σ₀ : Cut n) (vs : List (Fin n)) (i : ℕ) :
    |gain G w σ₀ vs i - gain G w' σ₀ vs i| ≤ ∑ e : G.edgeSet, |w e - w' e| := by
  rw [gain_eq, gain_eq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [← mul_sub, abs_mul]
  calc _ ≤ 1 * |w e - w' e| :=
        mul_le_mul_of_nonneg_right (abs_cutInd_sub_le _ _ e.1) (abs_nonneg _)
    _ = _ := one_mul _

/-- An improving run for grid weights `w₀` (mesh `u`) is still improving for every `w` with
`∑_e |w_e - w⁰_e| < u`. -/
theorem Improving.of_close {w₀ w : G.edgeSet → ℝ} {u : ℝ} (hu : 0 < u)
    (hgrid : ∀ e, ∃ k : ℤ, w₀ e = k * u) (hclose : ∑ e : G.edgeSet, |w e - w₀ e| < u)
    {σ₀ : Cut n} {vs : List (Fin n)} (h : Improving G w₀ σ₀ vs) : Improving G w σ₀ vs := by
  intro i hi
  have h1 := le_gain_of_grid hu hgrid (h i hi)
  have h2 := abs_le.mp (abs_gain_sub_le w w₀ σ₀ vs i)
  linarith [h2.1]

/-- `P` for grid weights is stable under perturbations of `ℓ¹` size `< u`. -/
theorem P.of_close {w₀ w : G.edgeSet → ℝ} {u : ℝ} (hu : 0 < u)
    (hgrid : ∀ e, ∃ k : ℤ, w₀ e = k * u) (hclose : ∑ e : G.edgeSet, |w e - w₀ e| < u)
    {T : ℕ} (h : P G w₀ T) : P G w T := by
  obtain ⟨σ₀, vs, hl, hi⟩ := h
  exact ⟨σ₀, vs, hl, hi.of_close hu hgrid hclose⟩

end FlipNCP
