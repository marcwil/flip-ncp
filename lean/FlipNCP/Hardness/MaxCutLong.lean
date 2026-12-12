import FlipNCP.Hardness.Model

/-!
# Max-Cut → LONG (paper: `prop:LONG`)

**LONG** asks whether there is an improving run of length `≥ L`. The paper reduces unweighted
Max-Cut on `G₀` (`n₀` vertices, `m` edges, maximum degree `≤ Δ`) to LONG with weights in
`{+1, -1, Δ+1}`:

* every vertex `u` gets an *anchor* leaf `a_u` with edge weight `Δ + 1`;
* every edge `e = {u, v}` (with a chosen orientation `u → v`) becomes a vertex `e` with
  `w(e,u) = +1`, `w(e,v) = -1`.

**Theorem** (`lam_longGraph`). The longest improving run of `G′` from any start has length
exactly `m + maxcut(G₀) + n₀`.

Proof.
* *Upper bound.* A vertex `u` or its anchor can flip only while the anchor edge is uncut
  (`sys_vtx_iff`, `sys_anc_iff`), so each pair `{u, a_u}` flips at most once. An edge vertex
  `e = (u,v)` can flip only if `σ_u ≠ σ_v` and `σ_e = σ_u` (`sys_ev_iff`); the potential
  `edgePot` (`= [cut](·[e unhappy] + r_u r_v) + [uncut] max(r_u, r_v)`, where `r_u` says that
  `u`'s anchor edge is still uncut) does not increase under any flip and drops at every flip
  of `e`. Hence `e` flips at most `1 + [e cut at the start]` times, and a run has length at
  most `n₀ + m + cut(σ₀) ≤ n₀ + m + maxcut(G₀)`.
* *Lower bound.* Start at a maximum cut with all anchor edges uncut and every edge vertex on a
  cut edge unhappy. Flip all of those, then process the vertices of `G₀` one by one in a fixed
  order: flip `u` (its anchor makes the gain `≥ 1`), then every edge vertex that it makes
  unhappy (`lower_bound`). Each cut edge's vertex flips once more (after its later endpoint),
  each uncut edge's vertex once (after its earlier endpoint).

`G₀` is given as a loopless multigraph `MGraph V E` (edges `E` with endpoints `src`, `tgt`);
simple graphs are the special case of an injective endpoint map. The reduction is computable
in polynomial time (this is not formalized).
-/

set_option linter.unusedSectionVars false

open Finset

namespace FlipNCP.Hardness

/-- A loopless multigraph with vertex type `V` and edge type `E`; edge `e` runs from `src e`
to `tgt e` (the orientation is only used to fix the signs of the reduction). -/
structure MGraph (V E : Type*) where
  src : E → V
  tgt : E → V
  loopless : ∀ e, src e ≠ tgt e

namespace MGraph

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : MGraph V E)

/-- Number of edges incident with `u`. -/
def degree (u : V) : ℕ := (univ.filter fun e => G.src e = u ∨ G.tgt e = u).card

/-- Number of edges cut by `τ`. -/
def cutSize (τ : V → Bool) : ℕ := (univ.filter fun e => τ (G.src e) ≠ τ (G.tgt e)).card

/-- The maximum cut. -/
def maxCut : ℕ := univ.sup G.cutSize

lemma cutSize_le_maxCut (τ : V → Bool) : G.cutSize τ ≤ G.maxCut :=
  Finset.le_sup (f := G.cutSize) (mem_univ τ)

lemma exists_maxCut : ∃ τ, G.cutSize τ = G.maxCut := by
  obtain ⟨τ, -, h⟩ := Finset.exists_mem_eq_sup (univ : Finset (V → Bool)) univ_nonempty G.cutSize
  exact ⟨τ, h.symm⟩

/-! ### The graph `G′` -/

/-- Vertices of `G′`: original vertices, anchors, edge vertices. -/
abbrev LV (V E : Type*) := V ⊕ V ⊕ E

/-- The vertex `u` of `G′`. -/
abbrev vtx (u : V) : LV V E := Sum.inl u
/-- The anchor `a_u`. -/
abbrev anc (u : V) : LV V E := Sum.inr (Sum.inl u)
/-- The edge vertex of `e`. -/
abbrev ev (e : E) : LV V E := Sum.inr (Sum.inr e)

/-- `w(e, u) ∈ {+1, -1, 0}`. -/
def inc (e : E) (u : V) : ℤ := (if G.src e = u then 1 else 0) - (if G.tgt e = u then 1 else 0)

/-- The field form (`J = -w`, `h = 0`) of the Max-Cut instance `G′` with anchor weight
`Δ + 1`. -/
def longGraph (Δ : ℤ) : Field (LV V E) where
  J x y := match x, y with
    | Sum.inl u, Sum.inr (Sum.inl u') => if u = u' then -(Δ + 1) else 0
    | Sum.inr (Sum.inl u'), Sum.inl u => if u = u' then -(Δ + 1) else 0
    | Sum.inr (Sum.inr e), Sum.inl u => - G.inc e u
    | Sum.inl u, Sum.inr (Sum.inr e) => - G.inc e u
    | _, _ => 0
  h _ := 0

lemma longGraph_isCut (Δ : ℤ) : (G.longGraph Δ).IsCut := fun _ => rfl

lemma longGraph_wf (Δ : ℤ) : (G.longGraph Δ).Wf := by
  constructor
  · rintro (u | u | e) (v | v | f) <;> simp [longGraph, eq_comm]
  · rintro (v | v | e) <;> simp [longGraph]

/-! ### Local rules -/

lemma phi_vtx (Δ : ℤ) (σ : Spin (LV V E)) (u : V) :
    (G.longGraph Δ).phi σ (vtx u) =
      -(Δ + 1) * sgn (σ (anc u)) - ∑ e, G.inc e u * sgn (σ (ev e)) := by
  simp [Field.phi, longGraph, Fintype.sum_sum_type, Finset.sum_neg_distrib]; ring

lemma phi_anc (Δ : ℤ) (σ : Spin (LV V E)) (u : V) :
    (G.longGraph Δ).phi σ (anc u) = -(Δ + 1) * sgn (σ (vtx u)) := by
  simp [Field.phi, longGraph, Fintype.sum_sum_type]

lemma phi_ev (Δ : ℤ) (σ : Spin (LV V E)) (e : E) :
    (G.longGraph Δ).phi σ (ev e) = sgn (σ (vtx (G.tgt e))) - sgn (σ (vtx (G.src e))) := by
  simp only [Field.phi, longGraph, Fintype.sum_sum_type, inc]
  simp only [neg_sub, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp

lemma abs_sum_inc_le (u : V) (x : E → ℤ) (hx : ∀ e, |x e| = 1) :
    |∑ e, G.inc e u * x e| ≤ G.degree u := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold degree
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_le_sum fun e _ => ?_
  rw [abs_mul, hx e, mul_one]
  unfold inc
  by_cases h1 : G.src e = u <;> by_cases h2 : G.tgt e = u <;> simp [h1, h2]

variable {G}

/-- A vertex of `G₀` may flip iff its anchor edge is uncut (given `deg ≤ Δ`). -/
lemma sys_vtx_iff {Δ : ℤ} (hΔ : ∀ u, (G.degree u : ℤ) ≤ Δ) (σ : Spin (LV V E)) (u : V) :
    (G.longGraph Δ).sys σ (vtx u) ↔ σ (vtx u) = σ (anc u) := by
  unfold Field.sys; rw [phi_vtx]
  have hb := abs_le.mp (G.abs_sum_inc_le u (fun e => sgn (σ (vtx u)) * sgn (σ (ev e)))
    (fun e => by rw [abs_mul, abs_sgn, abs_sgn, one_mul]))
  have hd := hΔ u
  have e1 : sgn (σ (vtx u)) * (-(Δ + 1) * sgn (σ (anc u)) - ∑ e, G.inc e u * sgn (σ (ev e))) =
      -(Δ + 1) * sgn (σ (vtx u) == σ (anc u)) -
        ∑ e, G.inc e u * (sgn (σ (vtx u)) * sgn (σ (ev e))) := by
    rw [← sgn_mul_sgn, mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e1]
  by_cases h : σ (vtx u) = σ (anc u)
  · have : (σ (vtx u) == σ (anc u)) = true := by simpa using h
    rw [this, sgn_true]; exact iff_of_true (by linarith) h
  · have : (σ (vtx u) == σ (anc u)) = false := by simpa using h
    rw [this, sgn_false]; exact iff_of_false (by linarith) h

/-- An anchor may flip iff its anchor edge is uncut. -/
lemma sys_anc_iff {Δ : ℤ} (hΔ : 0 ≤ Δ) (σ : Spin (LV V E)) (u : V) :
    (G.longGraph Δ).sys σ (anc u) ↔ σ (vtx u) = σ (anc u) := by
  unfold Field.sys; rw [phi_anc]
  have e1 : sgn (σ (anc u)) * (-(Δ + 1) * sgn (σ (vtx u))) =
      -(Δ + 1) * sgn (σ (vtx u) == σ (anc u)) := by rw [← sgn_mul_sgn]; ring
  rw [e1]
  by_cases h : σ (vtx u) = σ (anc u)
  · have : (σ (vtx u) == σ (anc u)) = true := by simpa using h
    rw [this, sgn_true]; exact iff_of_true (by linarith) h
  · have : (σ (vtx u) == σ (anc u)) = false := by simpa using h
    rw [this, sgn_false]; exact iff_of_false (by linarith) h

/-- An edge vertex may flip iff its edge is cut and it sits on the side of `src e`. -/
lemma sys_ev_iff (Δ : ℤ) (σ : Spin (LV V E)) (e : E) :
    (G.longGraph Δ).sys σ (ev e) ↔
      σ (vtx (G.src e)) ≠ σ (vtx (G.tgt e)) ∧ σ (ev e) = σ (vtx (G.src e)) := by
  unfold Field.sys; rw [phi_ev]
  generalize σ (vtx (G.src e)) = a; generalize σ (vtx (G.tgt e)) = b
  generalize σ (ev e) = c
  cases a <;> cases b <;> cases c <;> decide

/-! ### Upper bound -/

/-- The potential of an edge vertex, as a function of
`(σ_s, σ_t, σ_{a_s}, σ_{a_t}, σ_e)` for `e = (s, t)`. -/
def edgePot (xs xt as at' xe : Bool) : ℕ :=
  let rs := if xs = as then 1 else 0
  let rt := if xt = at' then 1 else 0
  if xs ≠ xt then (if xe = xs then 1 else 0) + rs * rt else max rs rt

/-- `edgePot` evaluated at a state. -/
def edgePotAt (G : MGraph V E) (e : E) (σ : Spin (LV V E)) : ℕ :=
  edgePot (σ (vtx (G.src e))) (σ (vtx (G.tgt e))) (σ (anc (G.src e))) (σ (anc (G.tgt e)))
    (σ (ev e))

/-- The pair `{u, a_u}` flips at most once. -/
lemma count_vtx_add_count_anc_le {Δ : ℤ} (hΔ : ∀ u, (G.degree u : ℤ) ≤ Δ) (u : V)
    {σ : Spin (LV V E)} {vs : List (LV V E)} (h : IsRun (G.longGraph Δ).sys σ vs) :
    vs.count (vtx u) + vs.count (anc u) ≤ 1 := by
  have hΔ0 : 0 ≤ Δ := le_trans (Int.natCast_nonneg _) (hΔ u)
  have hfl : (vs.filter fun x => x == vtx u || x == anc u).length =
      vs.count (vtx u) + vs.count (anc u) := by
    clear h
    induction vs with
    | nil => rfl
    | cons x vs ih =>
      by_cases h1 : x = vtx u
      · subst h1; simp [List.filter_cons, ih]; omega
      · by_cases h2 : x = anc u
        · subst h2; simp [List.filter_cons, ih]; omega
        · simp [List.filter_cons, h1, h2, ih, List.count_cons]
  rw [← hfl]
  let Φ : Spin (LV V E) → ℕ := fun τ => if τ (vtx u) = τ (anc u) then 1 else 0
  refine (filter_length_le_of_potential (R := (G.longGraph Δ).sys) _ Φ ?_ ?_ h).trans
    (by simp only [Φ]; split_ifs <;> simp)
  · intro τ x hx
    by_cases h1 : x = vtx u
    · subst h1
      have := (sys_vtx_iff hΔ τ u).mp hx
      simp [Φ, this, flip_of_ne τ (show anc u ≠ vtx u by simp)]
    · by_cases h2 : x = anc u
      · subst h2
        have := (sys_anc_iff hΔ0 τ u).mp hx
        simp [Φ, this, flip_of_ne τ (show vtx u ≠ anc u by simp)]
      · simp [Φ, flip_of_ne τ (Ne.symm h1), flip_of_ne τ (Ne.symm h2)]
  · intro τ x hx hA
    simp only [Bool.or_eq_true, beq_iff_eq] at hA
    rcases hA with rfl | rfl
    · have := (sys_vtx_iff hΔ τ u).mp hx
      simp [Φ, this, flip_of_ne τ (show anc u ≠ vtx u by simp)]
    · have := (sys_anc_iff hΔ0 τ u).mp hx
      simp [Φ, this, flip_of_ne τ (show vtx u ≠ anc u by simp)]

lemma edgePot_le_cut (xs xt as at' xe : Bool) :
    edgePot xs xt as at' xe ≤ 1 + (if xs ≠ xt then 1 else 0) := by
  revert xs xt as at' xe; decide

/-- An edge vertex flips at most `1 + [its edge is cut at the start]` times. -/
lemma count_ev_le {Δ : ℤ} (hΔ : ∀ u, (G.degree u : ℤ) ≤ Δ) (e : E)
    {σ : Spin (LV V E)} {vs : List (LV V E)} (h : IsRun (G.longGraph Δ).sys σ vs) :
    vs.count (ev e) ≤ 1 + (if σ (vtx (G.src e)) ≠ σ (vtx (G.tgt e)) then 1 else 0) := by
  have hst := G.loopless e
  refine (count_le_of_potential (R := (G.longGraph Δ).sys) (ev e) (G.edgePotAt e) ?_ ?_ h).trans
    (edgePot_le_cut _ _ _ _ _)
  · intro τ x hx
    have hΔ0 : 0 ≤ Δ := le_trans (Int.natCast_nonneg _) (hΔ (G.src e))
    unfold edgePotAt
    rcases x with u | u | f
    · have hu := (sys_vtx_iff hΔ τ u).mp hx
      simp only [flip_apply, reduceCtorEq, ite_false, Sum.inl.injEq]
      by_cases h1 : G.src e = u
      · subst h1
        simp only [ite_true, show G.tgt e ≠ G.src e from Ne.symm hst, ite_false]
        revert hu; generalize τ (vtx (G.src e)) = a; generalize τ (anc (G.src e)) = b
        generalize τ (vtx (G.tgt e)) = c; generalize τ (anc (G.tgt e)) = d
        generalize τ (ev e) = x
        revert a b c d x; decide
      · by_cases h2 : G.tgt e = u
        · subst h2
          simp only [ite_true, h1, ite_false]
          revert hu; generalize τ (vtx (G.tgt e)) = a; generalize τ (anc (G.tgt e)) = b
          generalize τ (vtx (G.src e)) = c; generalize τ (anc (G.src e)) = d
          generalize τ (ev e) = x
          revert a b c d x; decide
        · simp [h1, h2]
    · have hu := (sys_anc_iff hΔ0 τ u).mp hx
      simp only [flip_apply, reduceCtorEq, ite_false, Sum.inr.injEq, Sum.inl.injEq]
      by_cases h1 : G.src e = u
      · subst h1
        simp only [ite_true, show G.tgt e ≠ G.src e from Ne.symm hst, ite_false]
        revert hu; generalize τ (vtx (G.src e)) = a; generalize τ (anc (G.src e)) = b
        generalize τ (vtx (G.tgt e)) = c; generalize τ (anc (G.tgt e)) = d
        generalize τ (ev e) = x
        revert a b c d x; decide
      · by_cases h2 : G.tgt e = u
        · subst h2
          simp only [ite_true, h1, ite_false]
          revert hu; generalize τ (vtx (G.tgt e)) = a; generalize τ (anc (G.tgt e)) = b
          generalize τ (vtx (G.src e)) = c; generalize τ (anc (G.src e)) = d
          generalize τ (ev e) = x
          revert a b c d x; decide
        · simp [h1, h2]
    · have hf := (sys_ev_iff Δ τ f).mp hx
      simp only [flip_apply, reduceCtorEq, ite_false, Sum.inr.injEq]
      by_cases h1 : f = e
      · subst h1
        simp only [ite_true]
        revert hf; generalize τ (vtx (G.src f)) = a; generalize τ (anc (G.src f)) = b
        generalize τ (vtx (G.tgt f)) = c; generalize τ (anc (G.tgt f)) = d
        generalize τ (ev f) = x
        revert a b c d x; decide
      · simp [Ne.symm h1]
  · intro τ hx
    have hf := (sys_ev_iff Δ τ e).mp hx
    unfold edgePotAt
    simp only [flip_apply, reduceCtorEq, ite_false, ite_true, Sum.inr.injEq]
    revert hf; generalize τ (vtx (G.src e)) = a; generalize τ (anc (G.src e)) = b
    generalize τ (vtx (G.tgt e)) = c; generalize τ (anc (G.tgt e)) = d
    generalize τ (ev e) = x
    revert a b c d x; decide

/-- Every run of `G′` has length at most `n₀ + m + cut(σ₀)`. -/
lemma length_le {Δ : ℤ} (hΔ : ∀ u, (G.degree u : ℤ) ≤ Δ) {σ : Spin (LV V E)}
    {vs : List (LV V E)} (h : IsRun (G.longGraph Δ).sys σ vs) :
    vs.length ≤ Fintype.card E + G.cutSize (fun u => σ (vtx u)) + Fintype.card V := by
  rw [length_eq_sum_count, Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc,
    ← Finset.sum_add_distrib]
  have h1 : ∑ u, (vs.count (vtx u) + vs.count (anc u)) ≤ ∑ _u : V, 1 :=
    Finset.sum_le_sum fun u _ => count_vtx_add_count_anc_le hΔ u h
  have h2 : ∑ e, vs.count (ev e) ≤
      ∑ e, (1 + if σ (vtx (G.src e)) ≠ σ (vtx (G.tgt e)) then 1 else 0) :=
    Finset.sum_le_sum fun e _ => count_ev_le hΔ e h
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← card_eq_sum_ones, ← card_eq_sum_ones] at h2
  simp only [Finset.sum_const, card_univ, smul_eq_mul, mul_one] at h1
  unfold cutSize
  simp only [card_univ] at h2
  dsimp only [vtx, anc, ev] at h1 h2 ⊢
  omega

theorem lam_le_longGraph {Δ : ℤ} (hΔ : ∀ u, (G.degree u : ℤ) ≤ Δ) :
    lam (G.longGraph Δ).sys ≤ Fintype.card E + G.maxCut + Fintype.card V :=
  lam_le _ fun σ _ h => (length_le hΔ h).trans
    (by have := G.cutSize_le_maxCut (fun u => σ (vtx u)); omega)

/-! ### Lower bound -/

section Lower

variable {n : ℕ} (f : V ≃ Fin n) (τ : V → Bool)

/-- The rank of a vertex in the processing order. -/
def rk (u : V) : ℕ := (f u : ℕ)

/-- The edge is cut by `τ`. -/
def IsCutBy (e : E) : Prop := τ (G.src e) ≠ τ (G.tgt e)

/-- The endpoint after whose flip the edge vertex fires: the later endpoint of a cut edge,
the earlier endpoint of an uncut edge. -/
def trig (e : E) : V :=
  if τ (G.src e) ≠ τ (G.tgt e) then (if rk f (G.src e) < rk f (G.tgt e) then G.tgt e else G.src e)
  else (if rk f (G.src e) < rk f (G.tgt e) then G.src e else G.tgt e)

/-- The value of an edge vertex before it fires (after the initial flips of cut edges). -/
def base (e : E) : Bool :=
  if τ (G.src e) ≠ τ (G.tgt e) then τ (G.tgt e)
  else (if rk f (G.src e) < rk f (G.tgt e) then !τ (G.src e) else τ (G.src e))

/-- The state after the vertices of rank `< k` have been processed. -/
def stage (k : ℕ) : Spin (LV V E)
  | Sum.inl u => if rk f u < k then !τ u else τ u
  | Sum.inr (Sum.inl u) => τ u
  | Sum.inr (Sum.inr e) => if rk f (G.trig f τ e) < k then !G.base f τ e else G.base f τ e

/-- The start: a cut `τ`, anchors uncut, edge vertices of cut edges unhappy. -/
def init : Spin (LV V E)
  | Sum.inl u => τ u
  | Sum.inr (Sum.inl u) => τ u
  | Sum.inr (Sum.inr e) => if τ (G.src e) ≠ τ (G.tgt e) then τ (G.src e) else G.base f τ e

/-- The initial flips: all edge vertices of cut edges. -/
noncomputable def initFlips : List (LV V E) :=
  ((univ.filter fun e => τ (G.src e) ≠ τ (G.tgt e)).toList).map ev

/-- The vertex of rank `k`. -/
def uAt (k : ℕ) (hk : k < n) : V := f.symm ⟨k, hk⟩

/-- Processing the vertex `u`: flip it, then the edge vertices it triggers. -/
noncomputable def block (u : V) : List (LV V E) :=
  vtx u :: ((univ.filter fun e => G.trig f τ e = u).toList).map ev

lemma rk_uAt (k : ℕ) (hk : k < n) : rk f (uAt f k hk) = k := by simp [rk, uAt]

lemma eq_uAt_iff (k : ℕ) (hk : k < n) (w : V) : w = uAt f k hk ↔ rk f w = k := by
  constructor
  · rintro rfl; exact rk_uAt f k hk
  · intro h; unfold uAt; rw [Equiv.eq_symm_apply]; ext; exact h

lemma rk_inj {u w : V} (h : rk f u = rk f w) : u = w := by
  unfold rk at h; exact f.injective (Fin.ext h)

lemma nodup_map_ev (s : Finset E) : (s.toList.map ev : List (LV V E)).Nodup :=
  (Finset.nodup_toList s).map (fun a b h => by simpa using h)

lemma isRun_initFlips {Δ : ℤ} :
    IsRun (G.longGraph Δ).sys (G.init f τ) (G.initFlips τ) := by
  apply isRun_of_independent _ (nodup_map_ev _)
  intro v hv σ' hoff hv'
  simp only [initFlips, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
    true_and] at hv
  obtain ⟨e, he, rfl⟩ := hv
  rw [sys_ev_iff, hv', hoff (vtx (G.src e)) (by simp [initFlips]),
    hoff (vtx (G.tgt e)) (by simp [initFlips])]
  simp [init, he]

lemma final_initFlips : final (G.init f τ) (G.initFlips τ) = G.stage f τ 0 := by
  funext x
  unfold initFlips
  rw [final_of_nodup _ _ (nodup_map_ev _)]
  rcases x with u | u | e
  · simp [initFlips, init, stage]
  · simp [initFlips, init, stage]
  · simp only [initFlips, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and, Sum.inr.injEq, exists_eq_right, init, stage, Nat.not_lt_zero, ite_false]
    by_cases he : τ (G.src e) ≠ τ (G.tgt e)
    · simp only [he, ne_eq, not_false_eq_true, ite_true, base]
      revert he; cases τ (G.src e) <;> cases τ (G.tgt e) <;> simp
    · simp [he]

lemma length_initFlips : (G.initFlips τ).length = G.cutSize τ := by
  simp [initFlips, cutSize]

lemma isRun_block {Δ : ℤ} (hΔ : ∀ u, (G.degree u : ℤ) ≤ Δ) (k : ℕ) (hk : k < n) :
    IsRun (G.longGraph Δ).sys (G.stage f τ k) (G.block f τ (uAt f k hk)) := by
  set u := uAt f k hk with hu
  have hrku : rk f u = k := rk_uAt f k hk
  clear_value u
  refine ⟨(sys_vtx_iff hΔ _ u).mpr (by simp [stage, hrku]), ?_⟩
  apply isRun_of_independent _ (nodup_map_ev _)
  intro v hv σ' hoff hv'
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
    true_and] at hv
  obtain ⟨e, he, rfl⟩ := hv
  rw [sys_ev_iff, hv', hoff (vtx (G.src e)) (by simp), hoff (vtx (G.tgt e)) (by simp)]
  have hst := G.loopless e
  have hne : rk f (G.src e) ≠ rk f (G.tgt e) := fun h => hst (rk_inj f h)
  simp only [flip_apply, Sum.inl.injEq, reduceCtorEq, ite_false, stage, he, hrku, lt_irrefl]
  unfold trig at he
  unfold base
  by_cases hc : τ (G.src e) ≠ τ (G.tgt e)
  · simp only [hc, ne_eq, not_false_eq_true, ite_true] at he ⊢
    by_cases hlt : rk f (G.src e) < rk f (G.tgt e)
    · simp only [hlt, ite_true] at he
      subst he
      have h1 : G.src e ≠ G.tgt e := hst
      simp only [h1, ite_false, ite_true, hlt, hrku ▸ hlt]
      revert hc; cases τ (G.src e) <;> cases τ (G.tgt e) <;> simp <;> omega
    · simp only [hlt, ite_false] at he
      subst he
      have h1 : G.tgt e ≠ G.src e := Ne.symm hst
      have hlt' : rk f (G.tgt e) < rk f (G.src e) := by omega
      simp only [h1, ite_false, ite_true, hlt']
      revert hc; cases τ (G.src e) <;> cases τ (G.tgt e) <;> simp <;> omega
  · simp only [hc, ite_false] at he ⊢
    push Not at hc
    by_cases hlt : rk f (G.src e) < rk f (G.tgt e)
    · simp only [hlt, ite_true] at he ⊢
      subst he
      have h1 : G.tgt e ≠ G.src e := Ne.symm hst
      have hlt' : ¬ rk f (G.tgt e) < rk f (G.src e) := by omega
      simp only [h1, ite_false, ite_true, hlt', lt_irrefl, hc]
      cases τ (G.tgt e) <;> simp <;> omega
    · simp only [hlt, ite_false] at he ⊢
      subst he
      have h1 : G.src e ≠ G.tgt e := hst
      have hlt' : ¬ rk f (G.src e) < rk f (G.tgt e) := hlt
      simp only [h1, ite_false, ite_true, hlt', lt_irrefl, hc]
      cases τ (G.tgt e) <;> simp <;> omega

lemma final_block (k : ℕ) (hk : k < n) :
    final (G.stage f τ k) (G.block f τ (uAt f k hk)) = G.stage f τ (k + 1) := by
  set u := uAt f k hk with hu
  have hrku : rk f u = k := rk_uAt f k hk
  have hiff : ∀ w, w = u ↔ rk f w = k := eq_uAt_iff f k hk
  funext x
  unfold block
  rw [final_cons, final_of_nodup _ _ (nodup_map_ev _)]
  rcases x with w | w | e
  · simp only [List.mem_map, Finset.mem_toList, reduceCtorEq, and_false, exists_false,
      ite_false, flip_apply, Sum.inl.injEq, stage]
    by_cases hw : w = u
    · subst hw; simp [hrku]
    · have : rk f w ≠ k := fun h => hw ((hiff w).mpr h)
      simp only [hw, ite_false]
      by_cases h1 : rk f w < k
      · simp [h1, show rk f w < k + 1 by omega]
      · simp [h1, show ¬ rk f w < k + 1 by omega]
  · simp [stage, flip_apply]
  · simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
      Sum.inr.injEq, exists_eq_right, flip_apply, reduceCtorEq, ite_false, stage]
    by_cases he : G.trig f τ e = u
    · simp [he, hrku]
    · have : rk f (G.trig f τ e) ≠ k := fun h => he ((hiff _).mpr h)
      simp only [he, ite_false]
      by_cases h1 : rk f (G.trig f τ e) < k
      · simp [h1, show rk f (G.trig f τ e) < k + 1 by omega]
      · simp [h1, show ¬ rk f (G.trig f τ e) < k + 1 by omega]

lemma length_block (u : V) :
    (G.block f τ u).length = 1 + (univ.filter fun e => G.trig f τ e = u).card := by
  simp [block, add_comm]

lemma stages {Δ : ℤ} (hΔ : ∀ u, (G.degree u : ℤ) ≤ Δ) :
    ∀ k ≤ n, ∃ l, IsRun (G.longGraph Δ).sys (G.stage f τ 0) l ∧
      final (G.stage f τ 0) l = G.stage f τ k ∧
      l.length = k + (univ.filter fun e => rk f (G.trig f τ e) < k).card
  | 0, _ => ⟨[], trivial, rfl, by simp⟩
  | k + 1, hk => by
    obtain ⟨l, hr, hf, hl⟩ := stages hΔ k (by omega)
    have hk' : k < n := by omega
    refine ⟨l ++ G.block f τ (uAt f k hk'), ?_, ?_, ?_⟩
    · rw [isRun_append, hf]; exact ⟨hr, G.isRun_block f τ hΔ k hk'⟩
    · rw [final_append, hf, final_block]
    · rw [List.length_append, hl, length_block]
      have : (univ.filter fun e => rk f (G.trig f τ e) < k + 1) =
          (univ.filter fun e => rk f (G.trig f τ e) < k) ∪
            (univ.filter fun e => G.trig f τ e = uAt f k hk') := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          eq_uAt_iff f k hk']
        omega
      rw [this, Finset.card_union_of_disjoint]
      · ring
      · rw [Finset.disjoint_filter]; intro e _ h1 h2; rw [eq_uAt_iff f k hk'] at h2; omega

/-- A run of length `m + cut(τ) + n₀` exists, for every cut `τ`. -/
lemma exists_long_run {Δ : ℤ} (hΔ : ∀ u, (G.degree u : ℤ) ≤ Δ) :
    ∃ l, IsRun (G.longGraph Δ).sys (G.init f τ) l ∧
      l.length = Fintype.card E + G.cutSize τ + n := by
  obtain ⟨l, hr, -, hl⟩ := G.stages f τ hΔ n le_rfl
  refine ⟨G.initFlips τ ++ l, ?_, ?_⟩
  · rw [isRun_append, final_initFlips]; exact ⟨G.isRun_initFlips f τ, hr⟩
  · rw [List.length_append, length_initFlips, hl]
    have : (univ.filter fun e => rk f (G.trig f τ e) < n) = univ := by
      ext e; simp [rk]
    rw [this, card_univ]; ring

end Lower

/-- **Max-Cut → LONG** (paper: `prop:LONG`). For a loopless multigraph `G₀` with `m` edges,
`n₀` vertices and all degrees `≤ Δ`, the longest improving run of `G′` (anchor weight `Δ+1`,
edge-vertex weights `±1`) has length exactly `m + maxcut(G₀) + n₀`. -/
theorem lam_longGraph {Δ : ℤ} (hΔ : ∀ u, (G.degree u : ℤ) ≤ Δ) :
    lam (G.longGraph Δ).sys = Fintype.card E + G.maxCut + Fintype.card V := by
  apply le_antisymm (lam_le_longGraph hΔ)
  obtain ⟨τ, hτ⟩ := G.exists_maxCut
  obtain ⟨l, hr, hl⟩ := G.exists_long_run (Fintype.equivFin V) τ hΔ
  have := length_le_lam ((G.longGraph Δ).bounded (G.longGraph_wf Δ)) hr
  omega

end MGraph

end FlipNCP.Hardness
