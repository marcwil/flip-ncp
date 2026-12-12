import FlipNCP.Hardness.Lock

/-!
# The Independent Set lock (paper: `prop:P-np`)

For a graph `G` on `V` (`n₀ = |V|`) and `k : ℕ`, the base is the field instance
`J_{uu'} = -3` on edges, `h_u = 3(1 - deg u)`, so that `φ_u = 3 - 6·#{neighbours at +1}`
(`isField_phi`). It is coupled to `a*` with `c ≡ 1` and `κ = n₀ - 2k + 1` (`lockD`), so that
with the counter at `-1`, `φ_{a*} = 2(#{u at +1} - k) + 1` (`lockD_ast`).

* `lockD_noIS`: if `G` has no independent set of size `k`, then `L_t(S) ≤ n₀`
  (from `t0`, risen vertices form an independent set, never fall, and `a*` never fires).
* `lockD_IS`: if `G` has an independent set of size `≥ k`, then `L_t(D) + k + 1 ≤ L_t(S)`.
* `lockD_ast_pos`: the condition `λ_min ≥ k` of the proof of `prop:P-np`. If every `λ_j ≥ k` and some counter
  vertex is `+1`, then `a*` prefers `+1` in *every* state. This is the fact that the proof
  of Theorem B.3 (`lock_lam_le`) uses for this variant. For the counter `D(N',1)`,
  `counter_lamD` proves `λ_min ≥ 2·3^{N'-1}`, hence `λ_min ≥ k` for `k ≤ N'`.

The reduction is computable in polynomial time (not formalized).
-/

set_option linter.unusedSectionVars false

open Finset

namespace FlipNCP.Hardness.Lock

variable {V VD : Type*} [Fintype V] [DecidableEq V] [Fintype VD] [DecidableEq VD]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The Independent Set base field. -/
def isField : Field V where
  J u u' := if G.Adj u u' then -3 else 0
  h u := 3 * (1 - ((univ.filter (G.Adj u)).card : ℤ))

lemma isField_wf : (isField G).Wf :=
  ⟨fun u u' => by simp [isField, G.adj_comm], fun u => by simp [isField]⟩

/-- Number of neighbours of `u` at `+1`. -/
def upNbrs (τ : Spin V) (u : V) : ℕ := (univ.filter fun u' => G.Adj u u' ∧ τ u' = true).card

lemma isField_phi (τ : Spin V) (u : V) :
    (isField G).phi τ u = 3 - 6 * (upNbrs G τ u : ℤ) := by
  unfold Field.phi isField upNbrs
  have h1 : ∀ u', (if G.Adj u' u then (-3 : ℤ) else 0) * sgn (τ u') =
      -3 * ((if G.Adj u u' ∧ τ u' = true then 2 else 0) - (if G.Adj u u' then 1 else 0)) := by
    intro u'; by_cases ha : G.Adj u u' <;> cases τ u' <;> simp [ha, G.adj_comm u' u]
  simp only [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  push_cast; ring

/-- The lock of Theorem D. -/
def lockD (D : Field VD) (k : ℕ) : Field (LV V VD) :=
  lock (isField G) D (fun _ => 1) ((Fintype.card V : ℤ) - 2 * k + 1)

variable {G} {D : Field VD} {k : ℕ}

/-- Number of base vertices at `+1`. -/
def upCount (σ : Spin (LV V VD)) : ℕ := (univ.filter fun u => σ (bu u) = true).card

lemma lockD_bu {σ : Spin (LV V VD)} (ha : σ ast = false) (u : V) :
    (lockD G D k).sys σ (bu u) ↔
      (σ (bu u) = false ∧ upNbrs G (bpart σ) u = 0) ∨
        (σ (bu u) = true ∧ 1 ≤ upNbrs G (bpart σ) u) := by
  unfold Field.sys lockD
  rw [lock_phi_bu, isField_phi, ha]
  show sgn (σ (bu u)) * _ < 0 ↔ _
  cases σ (bu u) <;> simp <;> omega

lemma sum_sgn_up (σ : Spin (LV V VD)) :
    ∑ u, sgn (σ (bu u)) = 2 * (upCount σ : ℤ) - Fintype.card V := by
  have : ∀ u, sgn (σ (bu u)) = 2 * (if σ (bu u) = true then 1 else 0) - 1 := by
    intro u; cases σ (bu u) <;> simp
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const_zero, add_zero, nsmul_eq_mul, upCount, Finset.card_univ]
  push_cast; ring

lemma lockD_phi_ast (σ : Spin (LV V VD)) :
    (lockD G D k).phi σ ast = (∑ j, lamD D j * (1 + sgn (σ (dv j)))) +
      (2 * (upCount σ : ℤ) - 2 * k + 1) := by
  unfold lockD; rw [lock_phi_ast]
  simp only [one_mul, sum_sgn_up, mul_add, mul_one, Finset.sum_add_distrib]; ring

lemma lockD_ast {σ : Spin (LV V VD)} (hd : ∀ j, σ (dv j) = false) (ha : σ ast = false) :
    (lockD G D k).sys σ ast ↔ k ≤ upCount σ := by
  unfold Field.sys
  rw [lockD_phi_ast, ha]
  simp only [hd, sgn_false, add_neg_cancel, mul_zero, Finset.sum_const_zero, zero_add]
  omega

/-- **The condition `λ_min ≥ k`.** If every `λ_j ≥ k` and the counter is not at `-1`, then
`φ_{a*} > 0`: `a*` prefers `+1`. -/
lemma lockD_ast_pos (hlam : ∀ j, (k : ℤ) ≤ lamD D j) (σ : Spin (LV V VD)) {j : VD}
    (hj : σ (dv j) = true) : 0 < (lockD G D k).phi σ ast := by
  rw [lockD_phi_ast]
  have hnn : ∀ j', 0 ≤ lamD D j' * (1 + sgn (σ (dv j'))) := by
    intro j'
    have : 0 ≤ lamD D j' := by
      unfold lamD
      have := Finset.sum_nonneg fun u (_ : u ∈ univ) => abs_nonneg (D.J u j')
      have := abs_nonneg (D.h j'); linarith
    rcases sgn_eq_or (σ (dv j')) with h | h <;> rw [h] <;> nlinarith
  have := Finset.single_le_sum (fun j' _ => hnn j') (mem_univ j)
  rw [hj, sgn_true] at this
  have := hlam j
  have : (0 : ℤ) ≤ upCount σ := by positivity
  linarith

/-- An independent set. -/
def IsIndep (G : SimpleGraph V) (I : Finset V) : Prop := ∀ u ∈ I, ∀ u' ∈ I, ¬ G.Adj u u'

/-- The invariant of a run from `t0` (no independent set of size `k`). -/
lemma lockD_noIS_aux (hno : ∀ I, IsIndep G I → I.card < k) :
    ∀ (vs : List (LV V VD)) (σ : Spin (LV V VD)), σ ast = false → (∀ j, σ (dv j) = false) →
      IsIndep G (univ.filter fun u => σ (bu u) = true) → IsRun (lockD G D k).sys σ vs →
      vs.length + upCount σ ≤ Fintype.card V
  | [], σ, _, _, _, _ => by simpa [upCount] using Finset.card_le_univ _
  | x :: vs, σ, ha, hd, hI, h => by
    obtain ⟨hx, hrest⟩ := h
    rcases x with u | _ | j
    · rcases (lockD_bu ha u).1 hx with ⟨hu, h0⟩ | ⟨hu, h1⟩
      · let σ' := flip σ (bu u)
        have hσ' : ∀ u', σ' (bu u') = true ↔ σ (bu u') = true ∨ u' = u := by
          intro u'; simp only [σ', flip_apply]; by_cases e : u' = u
          · subst e; simp [hu]
          · simp [e]
        have hcount : upCount σ' = upCount σ + 1 := by
          unfold upCount
          rw [show (univ.filter fun u' => σ' (bu u') = true) =
              insert u (univ.filter fun u' => σ (bu u') = true) by
            ext u'; simp [hσ', or_comm]]
          rw [Finset.card_insert_of_notMem (by simp [hu])]
        have hI' : IsIndep G (univ.filter fun u' => σ' (bu u') = true) := by
          have hn : ∀ u', σ (bu u') = true → ¬ G.Adj u u' := by
            intro u' hu' hadj
            have : u' ∈ univ.filter fun u' => G.Adj u u' ∧ bpart σ u' = true :=
              Finset.mem_filter.mpr ⟨mem_univ _, hadj, hu'⟩
            unfold upNbrs at h0
            rw [Finset.card_eq_zero] at h0; rw [h0] at this; simp at this
          intro a ha' b hb'
          simp only [mem_filter, mem_univ, true_and, hσ'] at ha' hb'
          rcases ha' with ha' | rfl <;> rcases hb' with hb' | rfl
          · exact hI a (by simpa using ha') b (by simpa using hb')
          · exact fun h => hn a ha' (G.adj_comm _ _ |>.mp h)
          · exact hn b hb'
          · exact G.irrefl
        have := lockD_noIS_aux hno vs σ' (by simp [σ', flip_apply, ha])
          (fun j => by simp [σ', flip_apply, hd j]) hI' hrest
        simp only [List.length_cons]; omega
      · exfalso
        obtain ⟨u', hu'⟩ := Finset.card_pos.mp
          (show 0 < (univ.filter fun u' => G.Adj u u' ∧ bpart σ u' = true).card by
            unfold upNbrs at h1; omega)
        obtain ⟨-, hadj, hup⟩ := Finset.mem_filter.mp hu'
        exact hI u (by simpa using hu) u' (by simpa [bpart] using hup) hadj
    · have := (lockD_ast hd ha).1 hx
      have := hno _ hI
      exact absurd this (by unfold upCount at *; omega)
    · have := (lock_dv_locked _ D _ _ ha j).1 hx; rw [hd j] at this; exact absurd this (by simp)

/-- **Theorem D, no-instances.** If `G` has no independent set of size `k`, then
`L_t(S) ≤ n₀`. -/
theorem lockD_noIS (hno : ∀ I, IsIndep G I → I.card < k) :
    lamFrom (lockD G D k).sys t0 ≤ Fintype.card V :=
  lamFrom_le _ _ fun vs hvs => by
    have := lockD_noIS_aux hno vs t0 rfl (fun _ => rfl) (by simp [IsIndep, t0]) hvs
    omega

/-- **Theorem D, yes-instances.** If `G` has an independent set of size `≥ k`, then
`L_t(D) + k + 1 ≤ L_t(S)`. -/
theorem lockD_IS (hD : D.Wf) {I : Finset V} (hI : IsIndep G I) (hk : k ≤ I.card) :
    lamFrom D.sys t0 + k + 1 ≤ lamFrom (lockD G D k).sys t0 := by
  obtain ⟨wd, hwd, hl⟩ := exists_run_length_eq_lamFrom (D.bounded hD) t0
  let l := I.toList.map (bu (VD := VD))
  have hnd : l.Nodup := (Finset.nodup_toList I).map (fun _ _ h => Sum.inl_injective h)
  have hmem : ∀ x, x ∈ l ↔ ∃ u ∈ I, x = bu u := by
    intro x; simp [l, eq_comm]
  have hrun1 : IsRun (lockD G D k).sys t0 l := by
    refine isRun_of_independent l hnd t0 fun x hx τ hτ hτx => ?_
    obtain ⟨u, huI, rfl⟩ := (hmem x).1 hx
    have ha : τ ast = false := hτ _ (by simp [hmem])
    refine (lockD_bu ha u).2 (Or.inl ⟨hτx, ?_⟩)
    unfold upNbrs
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun u' _ ⟨hadj, hu'⟩ => ?_)
    by_cases h' : u' ∈ I
    · exact hI u huI u' h' hadj
    · have := hτ (bu u') (by simpa [hmem] using h'); simp [bpart, this, t0] at hu'
  let σ1 := final (t0 : Spin (LV V VD)) l
  have h1 : ∀ x, σ1 x = if x ∈ l then true else false := by
    intro x; simp only [σ1, final_of_nodup _ _ hnd]; split_ifs <;> rfl
  have h1a : σ1 ast = false := by rw [h1]; simp [hmem]
  have h1d : ∀ j, σ1 (dv j) = false := fun j => by rw [h1]; simp [hmem]
  have h1c : upCount σ1 = I.card := by
    unfold upCount; congr 1; ext u; simp [h1, hmem]
  let σ2 := flip σ1 ast
  have hrun : IsRun (lockD G D k).sys t0 (l ++ [ast] ++ wd.map dv) := by
    rw [isRun_append, isRun_append]
    refine ⟨⟨hrun1, (lockD_ast h1d h1a).2 (h1c ▸ hk), trivial⟩, ?_⟩
    rw [final_append]
    show IsRun _ σ2 _
    refine lift_D _ D _ _ wd (by simp [σ2, flip_apply, h1a]) ?_
    have : dpart σ2 = t0 := by funext j; simp [σ2, dpart, flip_apply, h1d j]; rfl
    rw [this]; exact hwd
  have := length_le_lamFrom ((lockD G D k).bounded
    (lock_wf _ _ _ _ (isField_wf G) hD)) hrun
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, l,
    Finset.length_toList] at this
  omega

end FlipNCP.Hardness.Lock
