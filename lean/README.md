# Lean formalization

A Lean 4 + Mathlib formalization of results of the paper *A no-coincidence principle for
FLIP* (`../paper/`). The paper builds on Chen, Guo, Vlatakis-Gkaragkounis, Yannakakis and
Zhang, *Smoothed complexity of local Max-Cut and binary Max-CSP*,
[arXiv:1911.10381](https://arxiv.org/abs/1911.10381) ("Chen et al." below).

Statements of the paper are referred to by their LaTeX label (for example `lem:lock`), with
the number they get in the compiled PDF in parentheses. To find one in the sources, run
`grep -rn 'label{lem:lock}' ../paper/sections`.

## Building

```bash
lake exe cache get   # download the precompiled Mathlib (recommended on a fresh clone)
lake build
```

This needs Lean `v4.35.0` (pinned in `lean-toolchain`; `elan` installs it) and Mathlib
`v4.35.0` (pinned in `lake-manifest.json`).

## Axiom checks

Three files print the axioms that the main theorems depend on:

```bash
lake env lean FlipNCP/Check.lean            # the principle
lake env lean FlipNCP/Hardness/Check.lean   # hardness of deciding P and Q
lake env lean FlipNCP/PBounds/Check.lean    # bounds on Pr[P]
```

`lake build` also runs them, since `FlipNCP.lean` imports them. Every theorem listed there
depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`
(`gap_arith` needs only `propext` and `Quot.sound`). No file contains `sorry`.

## What is and is not formalized

* **The principle** (Section 3). Completeness is proved. Soundness is proved from Chen et
  al.'s rank lemma (`lem:rank`), which is a hypothesis: `FlipNCP.RankLemma a` is a
  `Prop`-valued definition passed as an argument, not a Lean `axiom`, so it is visible in
  every theorem that uses it. The cited anti-concentration lemma (`lem:anticonc`) is proved
  (`FlipNCP.antiConcentration`).
* **Hardness of deciding `P`** (Section 5, Appendix C). The counter, the lock, the
  amplifier (for designated state `t ≡ -1`), field removal, the gauge change and the composed
  gap maps of `thm:P-pspace` and `prop:P-np` are proved, together with explicit bounds on the
  size of their output. Complexity classes, Turing machines and running times are not
  formalized: there is no cost model, and polynomial-time computability is only mentioned in
  docstrings. The cited one-start lemma (`lem:enforcing`) and membership in PSPACE
  (`prop:P-in-pspace`) are not formalized.
* **Hardness of deciding `Q`** (Section 6). Only the reduction from Max-Cut to LONG
  (`prop:LONG`), disjoint unions (`lem:disjoint`) and the gain computation of the Partition
  star (in `prop:Q-partition`) are formalized.
* **Bounds on run lengths** (Section 4, Appendix A). See the last table.
* **Not formalized at all**: the cost of verification (`prop:verification`), the finite-bit
  version (Appendix B), `prop:P-Tstar` (Appendix D), and the results of Appendix E.

## Names used in the Lean sources

Some Lean names and docstrings use their own numbering for the hardness results. It
corresponds to the paper as follows.

| In the Lean sources | In the paper |
|---|---|
| Theorem A (`theoremA_*`) | the amplifier lemma, `lem:amplifier` (Lemma 5.5) |
| Lemma 1, Lemma 2 (switch rules, base rule) | `cl:switch-rules` (Claim C.1), `cl:base-rule` (Claim C.2) |
| Lemma 3 (a proper group stays proper) | `cl:proper-closed` (Claim C.3) |
| Lemma F, Lemma S, Corollary 4 | `cl:freeze`, `cl:no-stale`, `cl:U3-reset` |
| Lemma 5.1–5.3 (`freeStart`, `u3Count_add_one_le`) | `cl:free-periods` (Claim C.7) |
| Lemma 6 (`winPot_step`) | `cl:window` (Claim C.8) |
| Corollary 7 (`switchFlips_add_one_le`) | `cl:switch-total` (Claim C.9) |
| Theorem B.1, B.2, B.3 | `lem:lock` (a), (b), (c) (Lemma 5.4) |
| Lemma 8 (`lemmaEight*`) | the counter lemma, `lem:counter` (Lemma 5.3) |
| Lemma M (`lemmaM`) | removing fields, `lem:fields` (Lemma 5.6) |
| Theorem C (`theoremC_*`) | the gap map of `thm:P-pspace` (Theorem 5.7) |
| Theorem D (`theoremD_*`) | the gap map of `prop:P-np` (Proposition 5.8) |
| lock vertex `a*` (`ast`) | gate vertex `g*` |
| amplifier switches `a_i, c_i, d_i`; groups in `P_0, …, P_3` | switches `x_i, y_i, z_i`; states `π_0, …, π_3` |
| level `i : Fin N` (0-based) | level `i + 1` |
| counter level vertices `a, a', b, b'` | `p_i, p'_i, s_i, s'_i` |
| `Λ_any`, `lam R` | `Λ` |
| `L_t`, `lamFrom R t` | `L_t` |

## The principle (Section 3)

Files `FlipNCP/Basic.lean`, `Certificate.lean`, `Arcs.lean`, `Soundness.lean`,
`AntiConcentration.lean`.

| Paper | Lean | Status |
|---|---|---|
| model of `sec:prelim-flip` (2.1): cut weight `F_w`, flips, runs, gains | `cutWeight`, `flipAt`, `cutAt`, `gain`, `Improving` (`Basic.lean`) | definitions |
| `F_w(σ) ∈ [−m, m]` (`sec:prelim-flip`) | `abs_cutWeight_le` | proved |
| verifier `V`, `P`, `Q`, threshold `T` (`sec:prelim-PQ`, 2.2) | `Accepts`, `P`, `Q`, `threshold` (`Certificate.lean`) | definitions |
| `prop:completeness` (3.3), `thm:ncp`(i) (3.1) | `completeness`; `completeness_blockLen` for any block length | proved |
| `lem:arc` (3.5): arc identity, `a ∈ {−2,0,2}^E`, dependence only on active vertices | `IsArc`, `arcs`, `arcVec`, `gain_add_gain`, `arcVec_congr`, `arcCoeff_eq_zero_of_not_mem`, `arcCoeff_mem` (`Arcs.lean`) | proved |
| `lem:slow-arcs` (3.6) | `arc_form_mem_of_accepts` | proved |
| `lem:rank` (3.7), cited | `RankLemma a` (`Soundness.lean`) | hypothesis |
| `lem:anticonc` (3.8), cited; the volume argument of `rem:shifted` (3.9) | `AntiConcentration`, proved as `antiConcentration` (`AntiConcentration.lean`), via `exists_square_minor`, `prob_le_of_minor`, `slice_le`, `pi_le_pi` | proved (for the intervals `[0, ε]`; shifted intervals are not stated) |
| `lem:count` (3.10): fewer than `ℓ` arcs, so `(4n)^ℓ` descriptions | `card_arcs_le`, `Q_subset_union` | proved |
| proof of `thm:ncp`(ii), Steps 1–3; `eq:series` | `Q_subset_union`, `descEvent_le`, `prob_Q_le` | proved from `RankLemma a` |
| `eq:series-xi`, with `ε` of `sec:prelim-PQ` | `tolerance`, `prob_Q_le_geom` | proved from `RankLemma a` |
| `thm:ncp`(ii) (3.1): `Pr[Q] = o(1)` uniformly | `soundness_of_rankLemma` (`∀δ>0 ∃N ∀n≥N ∀G, φ, law: Pr[Q] ≤ δ`); `soundness` also takes `AntiConcentration` as a hypothesis | proved from `RankLemma a` |
| `cor:P-rare` (3.2), `prop:quant` (3.11) | `prob_P_le_prob_Q`, `prob_P_tendsto_zero` (see the last table) | proved from `RankLemma a`; the constants `c`, `C` are not explicit |

Notes on the statements:

* The constant `c` of `lem:rank` is called `a` in Lean, and the condition `cC > 1` is `aC > 1`.
* Densities `≤ φ` are stated as `μ.map (W e) ≤ ENNReal.ofReal φ • volume`. Soundness and the lower bounds on
  `Pr[P]` do not assume support in `[−1,1]`; completeness and the upper bounds on `Pr[P]` do.
* `RankLemma` states `1 ≤ len B` explicitly; Chen et al. use it implicitly (they divide by
  `len B`). Without it the hypothesis would hold trivially with `B = []`.
* A flip sequence is *nontrivial* (`FlipNCP.Nontrivial`) if every arc vector is nonzero. The
  paper notes that this is equivalent to Chen et al.'s definition; that equivalence is not
  formalized.
* Vertices are `Fin n`, weights are indexed by the edge subtype `G.edgeSet`, cuts are
  `Fin n → Bool`, and positions in a run are 0-based.
* `arcVec` is defined as the coefficient vector of `w ↦ g_i + g_j`, so `gain_add_gain` is
  immediate; the content of `lem:arc` is in `arcVec_congr` and `arcCoeff_mem`. The union bound
  encodes the initial sides `τ` by one sign per position of `B` (`decodeCut`), which gives
  `2^ℓ` choices instead of `2^n`.

## Hardness of deciding `P` and `Q` (Sections 5 and 6, Appendix C)

Files in `FlipNCP/Hardness/`. The model (`Model.lean`) works on an arbitrary finite vertex
type: states are `V → Bool`, a flip system `R : FlipSys V` says which flips are allowed, and
`Field V` is the field model `(J, h)` of `sec:P:plan` (5.2) with integer weights. A Max-Cut
instance is `Field.ofCut w` (`J = −w`, `h = 0`). Designated states are gauged to all `false`
(`t0`). `Bridge.lean` connects this model to the `P` of Section 3.

| Paper | Lean | Status |
|---|---|---|
| `lem:disjoint` (6.2): longest runs of a disjoint union add | `lam_sum`, `lamFrom_sum`, `Field.lam_sum` (`Union.lean`) | proved |
| `prop:LONG` (6.6): `Λ(H) = m0 + maxcut(G0) + n0` | `MGraph.lam_longGraph` (`MaxCutLong.lean`) | proved, for loopless multigraphs and any anchor weight `Δ + 1` with `Δ ≥` the maximum degree |
| `prop:Q-partition` (6.5), the gain of the star | `exists_centre_gain_iff`, `centre_gain_eq_one_or_ge_three`, `abs_leaf_gain_ge` (`PartitionStar.lean`) | proved; the padding (`lem:padding`, `lem:gadget`, `prop:ordered-path`) is not formalized |
| `sec:P:plan` (5.2): no state repeats, so `L_t < 2^{|V|}` | `lamFrom_lt_two_pow` (`Lock.lean`) | proved |
| `sec:P:plan`: gauge change | `gauge_wf`, `isRun_gauge_t0`, `lam_gauge`, `lamFrom_gauge` (`Gauge.lean`) | proved |
| `lem:counter` (5.3), construction | `counter`, `card_CV`, `counter_wf` (`Counter.lean`) | definitions, proved |
| `lem:counter`, recursion of the proof | `Counter.ext_lower` (`2L_t + 2 ≤ L_t'`), `Counter.ext_upper` (`Λ' ≤ 2Λ + 2|S| + 2`) | proved |
| `lem:counter`, run of `≥ 2^{N'+1} − 2` flips and `Λ(D_{N'}) ≤ 10·2^{N'}` | `counter_lower`, `counter_upper`, `lemmaEightLower`, `lemmaEightUpper` (`TheoremC.lean`) | proved (the upper bound sharpened to `10·2^{N'} − 8N' − 10`; the lower bound needs `N' ≥ 1`) |
| `lem:counter`, weights `≤ 9^{N'}` | `counter_wb_succ` (every weight of `D_{n+1}` is `≤ 9^n`), `RR_counter`, `counter_lamD_le` (`Size.lean`) | proved |
| `lem:lock` (5.4) (a) | `Lock.lockB_noflip_two_pow` | proved |
| `lem:lock` (b) | `Lock.lockB_flip` (`L_t(D) + 2 ≤ L_t(S)`; with `counter_lower` this gives `L_t(S) ≥ 2^{N'}`) | proved |
| `lem:lock` (c) | `Lock.lock_lam_le` (`LockAny.lean`), `lockAnyBound_B`, `lockAnyBound_D` | proved, for any lock whose coupling satisfies `∑|c_u| − κ < 2λ_j` |
| `lem:amplifier` (5.5), rules `cl:switch-rules`, `cl:base-rule` (C.1, C.2) | `Amp.ampField_sys` (`Amplifier/Weights.lean`): the improving flips of the weighted gadget are exactly the moves of the rule system `Amp.sys` (`Amplifier/Rules.lean`); switch fields are never `0` | proved |
| `cl:proper-closed` (C.3) | `Amp.proper_flip` (Lemma 3, `Amplifier/Rules.lean`) | proved |
| `cl:freeze`, `cl:no-stale`, `cl:U3-reset`, `cl:free-periods` (C.4–C.7) | the invariant `Jreg`, `Amp.freeStart`, `Amp.u3Count_add_one_le` (`Amplifier/Upper.lean`) | proved, with a state invariant and potentials in place of the time-based claims |
| `cl:window` (C.8) | `Amp.winPot_step` (`Amplifier/Window.lean`), a window potential whose tables are checked by `decide` | proved |
| `cl:switch-total` (C.9) | `Amp.switchFlips_add_one_le` | proved |
| `lem:amplifier` for the rule system | `Amp.theoremA_rules` (`Amplifier/TheoremA.lean`), from `lam_le_rules` and `lam_ge_rules` | proved |
| `lem:amplifier` for the weighted gadget, `t ≡ −1` | `Amp.theoremA_field` | proved |
| `lem:fields` (5.6) | `Field.lemmaM` (`GroundVertex.lean`) | proved |
| `thm:P-pspace` (5.7), the arithmetic of the proof | `gap_arith` (`TheoremC.lean`) | proved |
| `thm:P-pspace`, the composed map is a gap reduction (`Λ ≥ T` versus `Λ < T/4`, `T = 2^{n_B+50}`) | `theoremC_gap` (for `B.Wf` and `Ω > ∑|h|`); `theoremC_gap_of` for an abstract counter; `theoremC_gauge` for an arbitrary start `q0` | proved |
| `prop:P-np` (5.8), the Independent Set lock | `Lock.lockD_noIS`, `Lock.lockD_IS` (`IndepSet.lean`) | proved |
| `prop:P-np`, `λ_j ≥ 2·3^{N'−1} ≥ k` keeps `g*` up | `counter_lamD`, `Lock.lockD_ast_pos` | proved |
| `prop:P-np`, the gap | `theoremD_gap` | proved for `k ≤ n0` |
| `thm:P-pspace`, `prop:P-np`: translation to `P` with weights in `[−1,1]` | `cutGraph`, `cutWeights`, `abs_cutWeights_le`, `cutWeight_flip`, `improving_iff_isRun`, `bridge`, `bridge_equiv` (`Bridge.lean`): `T ≤ Λ(F) ↔ FlipNCP.P (cutGraph F) (cutWeights F) T`; `theoremC_P`, `theoremD_P`, `theoremC_P_gauge` | proved |
| `thm:P-pspace`, `prop:P-np`: size of the output (`5n_B + 193` vertices, weights `≤ 2^{7n_B+222}(1+X)`) | `lock_wb`, `amp_wb`, `toCut_wb`, `omegaStar_le`, `card_finalC`, `card_finalD`, `finalC_wb`, `finalD_wb`, `finalC_wb_exact`, `finalD_wb_exact` (`Size.lean`) | proved |
| `thm:P-pspace`, `prop:P-np` for the explicit instances, with no hypothesis on `Ω` | `theoremC_sized`, `theoremD_sized` | proved |
| `lem:enforcing` (cited), `prop:P-in-pspace`, polynomial running time, `prop:tight`, `prop:P-Tstar`, Appendices D and E | | not formalized |

Two differences from the paper's presentation: the amplifier's base weights use the closed
form `ρ^i_j = 5^i(τ_j + Q)` of the paper's recursion, and in the upper bound of
`lem:amplifier` the paper's `2^N|S|` term for base flips outside free periods is absorbed into
the `7^N(|S|+1)` term.

## Bounds on `Pr[P]` (Section 4, Appendix A)

Files in `FlipNCP/PBounds/`. `P(G, w, T)` says that some run has at least `T` flips.

| Paper | Lean | Status |
|---|---|---|
| `P(T)` is antitone in `T` | `P_zero`, `P.mono` (`Deterministic.lean`) | proved |
| `prop:worst` (4.1): `Λ ≤ 2^{n−1} − 1` | `Improving.two_mul_length_succ_le`, `not_P_of_two_pow_le` | proved |
| footnote in `sec:prelim-flip`: the range of `F_w` has width `∑|w_e|` | `cutWeight_sub_le`, `Improving.length_mul_le` | proved |
| `prop:poly-weights` (A.1): weights on a grid `uℤ` | `gain_grid`, `le_gain_of_grid`, `not_P_of_grid` | proved |
| proof of `prop:exp-runs`: runs survive small perturbations | `abs_gain_sub_le`, `Improving.of_close`, `P.of_close` | proved |
| `cor:P-rare` (3.2): `Pr[P(T)] ≤ Pr[Q(ε)]` | `prob_P_le_prob_Q` (`Upper.lean`) | proved |
| `eq:series` for `P`; the tail bound behind `prop:tail` (4.3) | `prob_P_le` | proved from `RankLemma a`; `prop:tail` itself is not stated |
| `eq:series-xi` for `P` | `prob_P_le_geom` | proved from `RankLemma a` |
| `prop:quant` (3.11), uniform form (see its footnote) | `prob_P_tendsto_zero` | proved from `RankLemma a`; the constants are not explicit |
| `T*` written out | `threshold_tolerance` | proved |
| `prop:indep-runs` (4.4) | `gain_flip_congr`, `improving_of_indep`, `P_of_indep`, `ae_P_of_indep`, `prob_P_of_indep_eq_one`, `ae_P_one` (`Lower.lean`) | proved (no support assumption) |
| `cor:general-lower` (4.5) | the same, applied to an independent set | proved except the greedy choice of the independent set |
| `prop:exp-runs` (4.7) | `cutWeights_grid`, `counter_P`, `counter_P_of_close`, `ae_counter_P` (`Exponential.lean`) | proved with closeness `1/(2·9^N·m)` in place of `1/(9^N Δ)`; that the uniform laws satisfy the closeness hypothesis is not formalized |
| the other upper and lower bounds of Section 4 (literature, `prop:random-start`, paths) | | not formalized |

## Layout

```
FlipNCP.lean                    root, imports everything
FlipNCP/Basic.lean              model
FlipNCP/Certificate.lean        verifier, P, Q, T, completeness
FlipNCP/Arcs.lean               arcs, arc vectors
FlipNCP/Soundness.lean          hypotheses, union bound, soundness
FlipNCP/AntiConcentration.lean  proof of anti-concentration; soundness_of_rankLemma
FlipNCP/Check.lean              #print axioms for the principle
FlipNCP/Hardness.lean           hardness results (aggregator)
FlipNCP/Hardness/               Model, Union, GroundVertex, MaxCutLong, PartitionStar,
                                Amplifier/{Rules,Window,Upper,TheoremA,Weights},
                                Lock, IndepSet, Counter, LockAny, TheoremC, Bridge,
                                Gauge, Size, Check
FlipNCP/PBounds.lean            bounds on Pr[P] (aggregator)
FlipNCP/PBounds/                Deterministic, Upper, Lower, Exponential, Check
```
