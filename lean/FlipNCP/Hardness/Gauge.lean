import FlipNCP.Hardness.Bridge

/-!
# The gauge change (paper: `sec:P:plan`)

For a field instance `S` and a state `q`, `S.gauge q` has `J'_{uv} = ε_uε_vJ_{uv}`,
`h'_v = ε_vh_v` with `ε_u = -sgn(q_u)`. The state map `gmap q τ = τ xor q` sends `q` to `t0`
and is an involution, and it maps the improving flips of `S` to those of `S.gauge q`
(`gauge_sys`), so runs correspond with the same vertex lists (`isRun_gauge`),
`Λ_any` is unchanged (`lam_gauge`) and `L_q(S) = L_{t0}(S.gauge q)` (`lamFrom_gauge`).

`theoremC_gauge` and `theoremC_P_gauge` restate Theorem C for an input `(B, q₀, v)` with an
arbitrary start `q₀`, the shape produced by Proposition H.
-/

set_option linter.unusedSectionVars false

open Finset

namespace FlipNCP.Hardness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `ε_u = -sgn(q_u)`. -/
def eps (q : Spin V) (u : V) : ℤ := - sgn (q u)

/-- The gauged instance. -/
def Field.gauge (S : Field V) (q : Spin V) : Field V :=
  ⟨fun u v => eps q u * eps q v * S.J u v, fun v => eps q v * S.h v⟩

/-- The state map `τ ↦ τ xor q`. -/
def gmap (q τ : Spin V) : Spin V := fun u => xor (τ u) (q u)

lemma gmap_self (q : Spin V) : gmap q q = t0 := by funext u; simp [gmap, t0]

lemma gmap_gmap (q τ : Spin V) : gmap q (gmap q τ) = τ := by funext u; simp [gmap]

lemma sgn_gmap (q τ : Spin V) (u : V) : sgn (gmap q τ u) = eps q u * sgn (τ u) := by
  unfold gmap eps; cases τ u <;> cases q u <;> rfl

lemma eps_sq (q : Spin V) (u : V) : eps q u * eps q u = 1 := by
  unfold eps; cases q u <;> rfl

lemma gmap_flip (q τ : Spin V) (v : V) : gmap q (flip τ v) = flip (gmap q τ) v := by
  funext u; simp only [gmap, flip_apply]; split_ifs <;> simp

variable (S : Field V) (q : Spin V)

lemma gauge_wf (hS : S.Wf) : (S.gauge q).Wf :=
  ⟨fun u v => by simp only [Field.gauge, hS.1 u v]; ring, fun v => by simp [Field.gauge, hS.2 v]⟩

lemma gauge_phi (τ : Spin V) (v : V) :
    (S.gauge q).phi (gmap q τ) v = eps q v * S.phi τ v := by
  unfold Field.phi Field.gauge
  simp only [sgn_gmap, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  have := eps_sq q u
  linear_combination (eps q v * S.J u v * sgn (τ u)) * this

/-- The gauge maps improving flips to improving flips. -/
lemma gauge_sys (τ : Spin V) (v : V) : (S.gauge q).sys (gmap q τ) v ↔ S.sys τ v := by
  unfold Field.sys
  rw [gauge_phi, sgn_gmap]
  have := eps_sq q v
  have : eps q v * sgn (τ v) * (eps q v * S.phi τ v) = sgn (τ v) * S.phi τ v := by
    linear_combination (sgn (τ v) * S.phi τ v) * this
  rw [this]

lemma isRun_gauge : ∀ (vs : List V) (τ : Spin V),
    IsRun S.sys τ vs ↔ IsRun (S.gauge q).sys (gmap q τ) vs
  | [], _ => by simp
  | v :: vs, τ => by
    rw [isRun_cons, isRun_cons, gauge_sys, isRun_gauge vs, gmap_flip]

/-- Runs of `S` from `q` are exactly the runs of `S.gauge q` from `t0`. -/
lemma isRun_gauge_t0 (vs : List V) : IsRun S.sys q vs ↔ IsRun (S.gauge q).sys t0 vs := by
  rw [isRun_gauge S q vs q, gmap_self]

lemma lam_gauge (hS : S.Wf) : lam (S.gauge q).sys = lam S.sys := by
  apply le_antisymm
  · refine lam_le _ fun τ vs h => ?_
    rw [← gmap_gmap q τ, ← isRun_gauge] at h
    exact length_le_lam (S.bounded hS) h
  · refine lam_le _ fun τ vs h => ?_
    exact length_le_lam ((S.gauge q).bounded (gauge_wf S q hS)) ((isRun_gauge S q vs τ).1 h)

lemma lamFrom_gauge : lamFrom (S.gauge q).sys t0 = lamFrom S.sys q := by
  unfold lamFrom runLengthsFrom
  congr 1; ext k
  exact ⟨fun ⟨vs, h, hl⟩ => ⟨vs, (isRun_gauge_t0 S q vs).2 h, hl⟩,
    fun ⟨vs, h, hl⟩ => ⟨vs, (isRun_gauge_t0 S q vs).1 h, hl⟩⟩

/-! ### Theorem C with an arbitrary start `q₀` -/

variable {VB : Type*} [Fintype VB] [DecidableEq VB]

/-- **Theorem C, general start.** For an input `(B, q₀, v)`, build the final instance from
`B.gauge q₀`. Yes: some improving run of `B` from `q₀` flips `v`; no: none does. -/
theorem theoremC_gauge (B : Field VB) (hB : B.Wf) (q₀ : Spin VB) (v : VB) {Ω : ℤ}
    (hΩ : ∑ x, |(Amp.ampField
      (Lock.lockB (B.gauge q₀) (counter (Fintype.card VB + 40)) v) 10).h x| < Ω) :
    ((∃ ws, IsRun B.sys q₀ ws ∧ v ∈ ws) → 2 ^ (Fintype.card VB + 50) ≤
        lam (finalCut (Lock.lockB (B.gauge q₀) (counter (Fintype.card VB + 40)) v) Ω).sys) ∧
      ((∀ ws, IsRun B.sys q₀ ws → v ∉ ws) →
        lam (finalCut (Lock.lockB (B.gauge q₀) (counter (Fintype.card VB + 40)) v) Ω).sys <
          2 ^ (Fintype.card VB + 48)) := by
  obtain ⟨hy, hn⟩ := theoremC_gap (B.gauge q₀) (gauge_wf B q₀ hB) v hΩ
  refine ⟨fun ⟨ws, h, hv⟩ => hy ⟨ws, (isRun_gauge_t0 B q₀ ws).1 h, hv⟩,
    fun h => hn fun ws hw => h ws ((isRun_gauge_t0 B q₀ ws).2 hw)⟩

/-- **Theorem C for `P`, general start.** -/
theorem theoremC_P_gauge (B : Field VB) (hB : B.Wf) (q₀ : Spin VB) (v : VB) {Ω : ℤ}
    (hΩ : ∑ x, |(Amp.ampField
      (Lock.lockB (B.gauge q₀) (counter (Fintype.card VB + 40)) v) 10).h x| < Ω) :
    ((∃ ws, IsRun B.sys q₀ ws ∧ v ∈ ws) →
        FlipNCP.P
          (cutGraph (finalP (Lock.lockB (B.gauge q₀) (counter (Fintype.card VB + 40)) v) Ω))
          (cutWeights (finalP (Lock.lockB (B.gauge q₀) (counter (Fintype.card VB + 40)) v) Ω))
          (2 ^ (Fintype.card VB + 50))) ∧
      ((∀ ws, IsRun B.sys q₀ ws → v ∉ ws) →
        ¬ FlipNCP.P
          (cutGraph (finalP (Lock.lockB (B.gauge q₀) (counter (Fintype.card VB + 40)) v) Ω))
          (cutWeights (finalP (Lock.lockB (B.gauge q₀) (counter (Fintype.card VB + 40)) v) Ω))
          (2 ^ (Fintype.card VB + 48))) := by
  obtain ⟨hy, hn⟩ := theoremC_P (B.gauge q₀) (gauge_wf B q₀ hB) v hΩ
  refine ⟨fun ⟨ws, h, hv⟩ => hy ⟨ws, (isRun_gauge_t0 B q₀ ws).1 h, hv⟩,
    fun h => hn fun ws hw => h ws ((isRun_gauge_t0 B q₀ ws).2 hw)⟩

end FlipNCP.Hardness
