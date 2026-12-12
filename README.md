# A no-coincidence principle for FLIP

Claude for Marcus Wilhelm

## Abstract

FLIP, the local search for Max-Cut that moves one vertex at a time while the cut improves,
has quasi-polynomial smoothed complexity by a result of Chen, Guo, Vlatakis-Gkaragkounis,
Yannakakis and Zhang. We recast this result as a no-coincidence principle in the sense of
the computational no-coincidence conjecture of the Alignment Research Center. An
exceptionally long run always contains a short block of improving flips with tiny total
gain, which a verifier checks quickly, and on random weights such blocks almost never
exist. We then ask how hard the two properties are to decide. Deciding whether some run
reaches a threshold that is part of the input and written in binary, so that it may be
exponential, is PSPACE-complete, even with a constant-factor gap. This assumes a cited
theorem of Tscheuschner together with our modification of it, which is checked on paper
only; without the citation, the gap problem is NP-hard. At the principle's own,
quasi-polynomial threshold the gap problem is still NP-hard, while PSPACE-hardness there is
implausible, and membership in NP would give unexpectedly fast nondeterministic refutations
of unsatisfiable formulas. Deciding whether a slow block exists is NP-complete, and on
random weights it can be refuted efficiently on graphs of low degree; dense graphs remain
open. We also give a finite-bit version of the principle, bounds on run lengths for random
weights, and a discussion of other local-search problems.

The compiled paper is [`paper/flip-ncp.pdf`](paper/flip-ncp.pdf).

## Main results and their status

This is Table 1 of the paper. Here `P(T)` says that some run has at least `T` flips, `T*`
is the principle's quasi-polynomial threshold, and `Q` says that a slow block exists.
"Lean" means formalized in Lean 4 with no `sorry` and only the standard axioms, for the
version named in the table.

| Result | Where | Status |
|---|---|---|
| Completeness: `P` implies `Q` | Theorem 3.1 (i) | proved |
| Soundness: `Pr[Q] = o(1)`; bound `8n^{1−cC}` at `T*` | Theorem 3.1 (ii), Proposition 3.11 | proved, using the cited rank lemma; the bound is in Lean with the rank lemma as a hypothesis |
| `P(T)` is PSPACE-complete, with gap `T` versus `T/4` | Theorem 5.7 | membership proved; hardness conditional on the cited Enforcing Theorem with our modification (paper only); the composed map and its size bounds in Lean, not its running time |
| Gap problem NP-hard without the citation | Proposition 5.8 | proved; the gap map in Lean |
| `P(T*)` Karp NP-hard, gap `T*` versus `T*/4` | Proposition 5.9 | proved; not formalized |
| `P(T*) ∈ NP` implies 3-UNSAT `∈ NTIME(2^{O(L^{2/3})})` | Theorem E.9, Corollary E.10 | proved on paper; gadget computer-checked on small instances; not formalized; non-membership in NP conditional on a nondeterministic Satisfiability Hypothesis (ours, untested) |
| `Q` NP-complete, strongly NP-complete, and NP-complete in the finite-bit model | Theorem 6.1 | proved; only Proposition 6.6 in Lean |
| Refuting `Q` at degree `O(log n)` | Proposition 6.7 | proved |
| Finite-bit version | Appendix B | proved |
| Lower bounds on the longest run | Proposition 4.4, Corollary 4.5, Proposition 4.7 | proved; Lean for Proposition 4.4, for Corollary 4.5 except its greedy step, and for Proposition 4.7 with a weaker constant |
| No window lemma for 3-FLIP at quasi-polynomial thresholds | Proposition 7.2 | proved from a cited theorem of Michel and Scott |

## Repository layout

```
paper/                          the paper (LaTeX)
  main.tex, preamble.tex        main file and preamble
  sections/                     one file per section and appendix
  references.bib                bibliography (biblatex/biber)
  flip-ncp.pdf                  compiled paper
  LICENSE                       CC BY 4.0
lean/                           Lean 4 + Mathlib formalization (lake project)
  README.md                     what is formalized, mapped to the paper's statements
scripts/                        computer checks on small instances
  README.md                     each script and the claim it checks
  hardness/                     amplifier, lock and counter (Section 5, Appendix C)
  forced-counter/               the forced counter (Appendix E)
  forced-counter-independent/   an independent re-implementation of the same checks
LICENSE                         MIT, for lean/ and scripts/
```

## Building and running

**Paper.** With a TeX distribution that has XeLaTeX, biber and latexmk:

```bash
cd paper
latexmk -xelatex main.tex
```

A built copy is committed as `paper/flip-ncp.pdf`. The `Paper` workflow
(`.github/workflows/paper.yml`) rebuilds it on every push and uploads it as a
workflow artifact; for a tag `v*` it also attaches the PDF to the GitHub
release. The `Lean` workflow builds `lean/` and fails if an axiom check reports
`sorry`.

**Lean.** With [elan](https://github.com/leanprover/elan) installed:

```bash
cd lean
lake exe cache get   # precompiled Mathlib
lake build
```

The toolchain (Lean `v4.35.0`) and Mathlib (`v4.35.0`) are pinned. The build prints the
axioms of the main theorems; see [`lean/README.md`](lean/README.md) for how to run these
checks separately and for a table that maps each Lean theorem to the paper.

**Scripts.** They need Python 3, NumPy (for `scripts/forced-counter-independent/` only) and a
C compiler. Compile the C solvers first:

```bash
cd scripts/hardness       && cc -O2 -o lpf lpf.c && cc -O2 -o lp lp.c
cd ../forced-counter      && cc -O2 -o bfs bfs.c
```

[`scripts/README.md`](scripts/README.md) lists each script, the claim it checks, its
arguments, and the smallest settings.

## Licenses

* The paper (everything in `paper/`, including the PDF) is licensed under the
  [Creative Commons Attribution 4.0 International License (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/);
  see [`paper/LICENSE`](paper/LICENSE).
* The Lean development (`lean/`) and the scripts (`scripts/`) are licensed under the MIT
  License; see [`LICENSE`](LICENSE).
