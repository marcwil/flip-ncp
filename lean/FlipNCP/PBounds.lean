import FlipNCP.PBounds.Deterministic
import FlipNCP.PBounds.Upper
import FlipNCP.PBounds.Lower
import FlipNCP.PBounds.Exponential

/-!
# Bounds on `Pr[P]` (aggregator)

Formalizes bounds on `Pr[P]` from the paper (`sec:runs`, `prop:quant`, `app:pls`).

* `PBounds/Deterministic.lean`: `P` is antitone in `T`; no run has `2^{n-1}` moves; total gain
  `≤ ∑|w_e|`; the pseudo-polynomial bound for grid weights; stability of runs under small
  perturbations.
* `PBounds/Upper.lean`: `Pr[P(T)] ≤ Pr[Q(ε)]` for `T ≥ threshold G ε`, and the resulting tail
  bound and `Pr[P] → 0` (rank lemma as a hypothesis).
* `PBounds/Lower.lean`: `Pr[P(T)] = 1` for `T ≤` the size of an independent set of non-isolated
  vertices.
* `PBounds/Exponential.lean`: the counter `D(N,1)` keeps its run of `2^{N+1} - 2` moves under
  perturbations of size `1/(2·9^N·m)` per edge.
-/
