import FlipNCP.Basic
import FlipNCP.Certificate
import FlipNCP.Arcs
import FlipNCP.Soundness
import FlipNCP.AntiConcentration
import FlipNCP.Check
import FlipNCP.Hardness
import FlipNCP.Hardness.Check
import FlipNCP.PBounds
import FlipNCP.PBounds.Check

/-!
# A no-coincidence principle for FLIP — Lean formalization

Formalization of results of the paper "A no-coincidence principle for FLIP" (`../paper/`),
which builds on Chen, Guo, Vlatakis-Gkaragkounis, Yannakakis, Zhang,
*Smoothed complexity of local Max-Cut and binary Max-CSP*, arXiv:1911.10381v1.

* `FlipNCP/Basic.lean`: the model (cuts, cut weight, flips, executions, gains).
* `FlipNCP/Certificate.lean`: verifier `V`, predicates `P`, `Q`, threshold `T`,
  completeness `P → Q` (paper: `prop:completeness`).
* `FlipNCP/Arcs.lean`: arcs and arc vectors.
* `FlipNCP/Soundness.lean`: the two black boxes as hypotheses, union bound, `P[Q] → 0`.
* `FlipNCP/AntiConcentration.lean`: proof of the anti-concentration hypothesis, and
  `soundness_of_rankLemma`, which assumes only the rank lemma.
* `FlipNCP/Check.lean`: prints the axioms used by the main theorems.
* `FlipNCP/Hardness.lean`: hardness results for FLIP (disjoint unions, Lemma M = `lem:fields`,
  Max-Cut → LONG, Partition star, the ordered amplifier (Theorem A = `lem:amplifier`), the lock,
  Theorems C and D = `thm:P-pspace` and `prop:P-np`; see `README.md` for these names);
  `FlipNCP/Hardness/Check.lean` prints their axioms.
* `FlipNCP/PBounds.lean`: upper and lower bounds on `Pr[P]` (deterministic bounds, the bound
  from completeness + soundness, independent-set and counter lower bounds);
  `FlipNCP/PBounds/Check.lean` prints their axioms.
-/
