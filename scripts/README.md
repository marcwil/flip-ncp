# Computer checks

These scripts check gadgets of the paper by exhaustive search on small instances. Each
check confirms a statement on the instances it runs; none of them is a proof. References
are to the paper in `../paper/` by section and by LaTeX label, so they can be found with
`grep -r 'label{...}' ../paper/sections`.

## Requirements

* Python 3 (tested with 3.14). Only `forced-counter-independent/` needs NumPy.
* A C compiler for four small solvers. Compile them in their own folder before running
  the scripts that call them; the scripts call them as `./lpf`, `./bfs` and `./lpk`, so run those
  scripts from the folder they are in.

  ```bash
  cd hardness       && cc -O2 -o lpf lpf.c && cc -O2 -o lp lp.c
  cd ../forced-counter && cc -O2 -o bfs bfs.c
  cd ../lock-any-start && cc -O2 -o lpk lpk.c
  ```

## `hardness/`: amplifier, lock and counter (Section 5, Appendix C)

| Script | What it does | Paper claim |
|---|---|---|
| `amp3.py` | Builds the amplifier `A_N(S)` in the field model, with the weights of App. C.1, and a few test bases (empty, isolated biased vertices, Independent Set gadgets, a locked counter). Library; also writes instances for `lpf`. The switches `a_i, c_i, d_i` are the paper's `x_i, y_i, z_i`. | construction of `lem:amplifier` (`sec:P:amplifier`, `sec:amp:weights`) |
| `check3.py` | Evaluates the local field of every switch and base vertex in every state of `A_N(S)` (`N ≤ 5` for the empty base, `N ≤ 4` for the others) and compares its sign with the switch rules and the base rule. No arguments. | `cl:switch-rules`, `cl:base-rule` |
| `abstract3.py` | A second implementation that uses only the rule system (no weights). Compares the longest run, from any start and from `t`, with the C solver `lpf` on the weighted gadget, and maximises the number of switch flips and of free-period starts. Usage: `python3 abstract3.py Nmax base...` with bases from `empty`, `bias+3`, `bias-3`, `IS(P3)`, `IS(K3)`, `IS(ind3)`, `lock-yes`, `lock-no`. Calls `./lpf`. | `lem:amplifier`; the switch-flip counts in the footnote after `lem:amplifier`; `cl:free-periods`, `cl:switch-total` |
| `window3.py` | With the switches above level `i` frozen, level `i` flips at most 6 times, over all states and runs. No arguments. | `cl:window` |
| `lock3.py` | End-to-end toy of the chain `(B, q0, v)` → lock `S` → amplifier `A_N(S)`, with `B` a single vertex and the counter `D_1`, `D_2`; compares the rule system with `lpf`. No arguments. Calls `./lpf`. | `lem:lock`, `lem:amplifier` |
| `gen.py` | Prints the counter `D(N, k)` as a Max-Cut edge list (`n m`, then `u v w`). The paper's counter `D_N` is `k = 1`. Usage: `python3 gen.py N k`. | construction of `lem:counter` |
| `lp.c` | Longest improving run of a Max-Cut instance (read from stdin in the format of `gen.py`), over all starts and from the all-equal start, by memoised search on the hypercube. Usage: `python3 gen.py 2 1 \| ./lp`. | `lem:counter` (both bounds, small `N`) |
| `lpf.c` | The same for a field instance (format of `amp3.dump`). Called by `abstract3.py`, `lock3.py`, `amp.py`, `amp2.py`. | |
| `lp2.py` | Independent Python check of `lp.c`: longest run by dynamic programming over cuts sorted by cut weight, and a replay of the run used in the lower bound of `lem:counter`. Usage: `python3 gen.py N k > D_N_k.txt; python3 lp2.py D_N_k.txt` (the file name must have this form). | `lem:counter` |
| `verify_maxcut.py` | Brute-force check of `Λ(H) = m0 + maxcut(G0) + n0` on 40 random small graphs. No arguments. | `prop:LONG` |
| `amp.py`, `amp2.py` | An earlier version of the amplifier. `amp3.py` uses them only to build its test bases `base_is` and `base_locked` (with zero levels). Their levels are not the gadget of the paper. | |

`abstract3.py` prints, next to each count, the bounds of an earlier version of the analysis
(for example `8^N - 1` switch flips). The paper's bounds are those of `cl:switch-total`
(`7^N - 1`) and `cl:free-periods` (`2^N` free periods).

## `forced-counter/`: the forced counter (Appendix E)

The original checks of the forced counter `B_φ` of App. E (`sec:nqp:counter`).

| Script | What it does | Paper claim |
|---|---|---|
| `fc.py` | Builds `B_φ` for a CNF formula `φ`, and checks on random formulas that the flag vertex `v` is reachable from the start if and only if `φ` is unsatisfiable (380 formulas per seed). Usage: `python3 fc.py SEED`. Calls `./bfs`; writes `inst.txt`. | `prop:fc` |
| `bfs.c` | Searches all states reachable from the all-`(-1)` start and reports whether `v` can flip, and how many states were seen. Reads an instance file written by `fc.py`. | |
| `big.py` | The same check for a few larger formulas (`N = 5, 6`). No arguments. Calls `./bfs`; writes `inst2.txt`. | `prop:fc` |
| `rules.py` | Evaluates every local field in every state (with `v` down) of 25 small formulas and compares its sign with the local rules. No arguments. | `lem:fc-rules` |
| `glock.py` | Exhaustive search on 1050 small random instances of the general lock, for both bounds. No arguments. Imports `gen.py` from this folder. | `lem:glock` |
| `gen.py` | Copy of `hardness/gen.py` (the counter), used by `glock.py`. | |

## `forced-counter-independent/`: an independent re-implementation (Appendix E)

A second implementation of the same checks, written from the construction in the paper
alone. All scripts need NumPy and can be run from any folder.

| Script | What it does | Paper claim |
|---|---|---|
| `fc.py` | Builds `B_φ`. Library. | construction of `prop:fc` |
| `rules.py` | Evaluates every local field in every state of random small formulas and compares its sign with the local rules. Usage: `python3 rules.py SEED TRIALS` (defaults `1 40`). | `lem:fc-rules` |
| `bfs2.py` | Searches all reachable states of random formulas and checks that `v` can flip if and only if the formula is unsatisfiable, and that no clause vertex rises while its clause is satisfied. Prints each such rise. Usage: `python3 bfs2.py SEED TRIALS`. | `prop:fc` |
| `bfs.py` | The first version of `bfs2.py`. It also counts, as "closure-violations", two invariants that the paper does not claim (a flip of `z_i` that does not increase the counter by exactly one, and a `z_i` that falls); these counts are nonzero. The `agree`/`bad` counts are the check of `prop:fc`. Usage: `python3 bfs.py SEED TRIALS`. | `prop:fc` |
| `fc_mut.py`, `rules_mut.py` | Mutation test: `fc_mut.py` changes one field of the construction by one, and `rules_mut.py` runs `rules.py` on it. It should report violations, which shows that the check can fail. Usage: `python3 rules_mut.py SEED TRIALS`. | |

## `lock-any-start/`: the Independent Set lock from every start (Appendix D)

| Script | What it does | Paper claim |
|---|---|---|
| `check_lock.py` | Builds the lock `S = S(G0, k, N')` of App. D (selection vertices, gate `g*`, counter `D_{N'}` in field form `J = -w`, `h = 0`) and computes, by longest-path DP over all `2^|S|` states, `L_t(S)`, `Λ(S)`, `Λ(D)` and, for each kind of vertex (selection, gate, counter), the largest number of flips of that kind in a run from any start. Compares them with parts (a)–(c), the three bounds per kind in the proof of (c), and `λ_j ≥ k`. Instances: random graphs `G0` with `n0 ≤ 7` (all labelled graphs for `n0 ≤ 3`), every `k ≤ n0`, `N' ≤ 3`, fixed seeds. Two variants: `S` as stated, only where `eq:Tstar-lam` holds, and `S` with the counter block (couplings in `D`, `J_{g* j}`, `h_j`, and `Σ λ_j` in `h_{g*}`) multiplied by `n0`. It also runs, and reports separately, unscaled instances that violate `eq:Tstar-lam`; the lemma claims nothing for them. The counter is `gen.build(N', 1)` imported from `../hardness/gen.py`; the script first checks it against a re-implementation of the construction of `lem:counter`, and checks the weight bound, the run from all `-1` and `Λ(D) ≤ 10·2^{N'}`. Usage: `python3 check_lock.py [--quick]`. Calls `./lpk`. | `lem:Tstar-lock` |
| `lpk.c` | Longest improving run of a field instance over all starts and from all `-1`, and the largest number of flips of each vertex kind, by memoised search on the hypercube (reports a cycle if one is found). Reads `n`, the kinds, `h` and the matrix `J` from stdin. | |
| `full_output.txt` | Output of the full run. | |

The full run checks 2065 instances (988 unscaled, 1077 scaled) and takes about one minute;
`--quick` (`N' ≤ 2`, fewer graphs) takes under a second. Result: no violation of any
claim, in either variant. The minimum slack is `0` for (b), for the selection bound and for
the counter bound, `1` for (a) and the gate bound, and `2` for (c). On the 169 unscaled
instances outside `eq:Tstar-lam`, `λ_j ≥ k` fails 83 times and the counter bound
`4N' + Λ(D)` fails 14 times (by at most 2), so there the hypothesis is needed; this also shows
that the check can fail.

## Smallest settings

Each of the following finishes in a few seconds:

```bash
cd hardness
python3 check3.py
python3 abstract3.py 1 empty lock-yes lock-no
python3 window3.py
python3 lock3.py
python3 verify_maxcut.py
python3 gen.py 2 1 | ./lp
cd ../forced-counter
python3 rules.py
python3 fc.py 1
python3 big.py
python3 glock.py
cd ../forced-counter-independent
python3 rules.py 1 3
python3 bfs2.py 1 5
python3 rules_mut.py 1 3
cd ../lock-any-start
python3 check_lock.py --quick
```
