# 27 · Alon–Jaeger–Tarsi nowhere-zero vectors

**Partial results, 3 December 2026.** The existence of a nowhere-zero input with nowhere-zero image for every invertible matrix over every finite field of order at least four remains unresolved in this investigation.

## Known range

Alon and Tarsi proved the assertion over nonprime fields of the stated sizes. Nagy and Pach cover every prime p>61 except 79. Their April 2026 note proposes an additional group-ring conjecture sufficient for AJT. The unreviewed August 2026 preprint of Zeng, Liu and Ratnavelu proves the prime-field bound n ≤ 2^(p−2). Its Theorem 1.1 includes equality via the half-rank classification. We found no full resolution in the sources searched. The field sizes left by these results are the primes from 5 through 61 and 79. The first case beyond these bounds is n=9 over F₅. [Original paper](https://web.math.princeton.edu/~nalon/PDFS/Publications/A%20nowhere-zero%20point%20in%20linear%20mappings.pdf) · [JEMS theorem](https://ems.press/journals/jems/articles/14298707) · [Group-ring implication](https://arxiv.org/abs/2604.26320) · [Dimension bound](https://www.preprints.org/manuscript/202608.1194) · [Tracked problem and formal statement](https://lefttosolve.com/p/opg-a-nowhere-zero-point-in-a-linear-mapping)

## What the partial arguments establish

* At n=2^(p−2)+1, every presentation of a counterexample by complementary bases requires a row pair proportional up to coordinatewise signs. The two sign classes must each contain at least three positions. At n=2^(p−2)+2 the pair is still forced, with a descent available for a small sign class. Over F₅, invertibility of the entrywise square of A or its inverse suffices through dimension 11. [Proof from the permanent-rank recurrence](boundary.md)
* In every dimension, a matrix differing from an invertible monomial matrix by rank r has a nowhere-zero point if q ≥ 2r+1. [Proof by conditioning on the rank-r image](low-rank.md)
* A least-dimensional counterexample admits no partition of its labelled forms into two proper spans meeting in a line. [Proof by gluing functionals](separation.md)
* Over F₅, a partial assignment extends across a fresh coordinate whenever it completes at most three rows with nonzero slope in that coordinate. The Lean development checks the adaptive iteration and a matrix extension with three new rows. [Lean source](lean/SparseColumn.lean)

## Reproduction and verification scope

Run the following in this directory with Python 3.8+ and Lean 4.19.0 (standard library only).

```sh
python3 check.py
python3 basis_search.py
lean -DwarningAsError=true lean/SparseColumn.lean
```

The script compares complementary-permanent bilinear forms with direct permanents on 5,625 instances and exercises the structural tests on invertible I+cJ examples of orders 9–11. The basis-search script constructs a nine-dimensional matrix for which both original presentations pass the signed-pair tests. Exchanging one input and output form removes every signed pair. The script also finds and multiplies out a witness in the original coordinates. The output columns of check.py are n, c, number of signed pairs, and whether the inverse has nonsingular entrywise square. Lean checks `AJT.solveStages` and `AJT.extendMatrix` with `propext` only. It uses arithmetic on Fin 5. It does not formalize the permanent-rank results, the perturbation theorem or the general finite-field conjecture.

The outstanding case includes dense matrices that survive all changes of complementary bases. The row-pair and square tests are necessary conditions for failure. Passing them supplies no counterexample certificate. A further argument would need to dispose of such configurations or explicitly check every torus input of an invertible candidate. These notes and checks were developed with OpenAI Codex. No priority is asserted for the partial criteria.
