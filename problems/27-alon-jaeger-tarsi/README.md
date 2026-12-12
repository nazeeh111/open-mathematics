# 27 · Alon–Jaeger–Tarsi nowhere-zero vectors

**Partial result, 11 December 2026.** Every invertible matrix of order at most **15** over every finite field of order at least four has a nowhere-zero input with nowhere-zero image. The unrestricted conjecture remains open in this investigation.

[Preprint (PDF)](fifteen.pdf) · [LaTeX](fifteen.tex) · [arXiv source package](fifteen-arxiv.zip) · [Proof for dimension 15](small-covers/distance.md) · [Certificate replay](verification.md) · [Dimension 16](dimension16/README.md) · [Larger primes](prime-descent.md)

The [preprint](fifteen.pdf) gives a single proof of the matrix and list results, the dimension-sixteen restrictions and the larger-prime descent. Its simultaneous induction removes the need to enumerate basis exchanges. Run `python3 paper_check.py` for the finite steps. The earlier arguments and their checks remain available below.

## Known range

Alon and Tarsi proved the assertion over nonprime fields of the stated sizes. Nagy and Pach cover every prime p>61 except 79. Their April 2026 note proposes an additional group-ring conjecture sufficient for AJT. The unreviewed August 2026 preprint of Zeng, Liu and Ratnavelu proves the prime-field bound n ≤ 2^(p−2). Its Theorem 1.1 includes equality via the half-rank classification. We found no full resolution in the sources searched. The field sizes left by these results are the primes from 5 through 61 and 79. The TCSExam authors report a separately rebuilt Lean proof in dimension nine over F₅, a result missed in the initial status check. The [SII MathRSI team](https://github.com/lisresearchgroup/math-rsi/tree/8db0fda3c6357d7e6d132e1a67956b36a8d7ba2d/case-studies/ajt) independently reports the homogeneous and affine problems through thirteen. The first remaining case here is sixteen over F₅. [TCSExam, Appendix F.3](https://moonshotai.github.io/TCSExam/paper/tcsexam.pdf#page=45) [Original paper](https://web.math.princeton.edu/~nalon/PDFS/Publications/A%20nowhere-zero%20point%20in%20linear%20mappings.pdf) · [JEMS theorem](https://ems.press/journals/jems/articles/14298707) · [Group-ring implication](https://arxiv.org/abs/2604.26320) · [Dimension bound](https://www.preprints.org/manuscript/202608.1194) · [Tracked problem and formal statement](https://lefttosolve.com/p/opg-a-nowhere-zero-point-in-a-linear-mapping)

The problem registry marks its nonprime-field reduction R1.H2 as proved. Its source and pinned dependencies were unavailable for an independent Lean rebuild here. The mathematical nonprime-field conclusion used above follows from Alon and Tarsi’s published theorem. [Registry and reduction](https://lefttosolve.com/p/opg-a-nowhere-zero-point-in-a-linear-mapping)

## The five-element field through dimension fifteen

The [one-extra-form theorem](small-covers/ten_cover.md) now holds through rank twelve. A least compressed cover would have distance at least eight. In rank ten that forces at least 163 five-circuits and an overlap on seven labels. The [split coset certificate](small-covers/distance.md) excludes such a cover. This closes the [order-fifteen reduction](dimension15/README.md), even though the averaged rational constraints there remain feasible.

In dimension sixteen, [two integer certificates](dimension16/README.md) force at least two five-circuits and seven projective dependencies of weight at most six in a failure. A first one-extra-form failure would have rank thirteen or fourteen. The [general descent](prime-descent.md) gives a distance condition for least obstructions to a stronger problem over primes p≥7. It leaves the unrestricted prime cases unresolved.

### Earlier results

Every invertible matrix of order at most fourteen over F₅ admits a nowhere-zero point. This covers all eligible finite fields through dimension fourteen when combined with the nonprime-field theorem and Yu’s bound for primes at least seven. The dimension-fourteen proof excludes six labels of rank four, classifies the possible projections of directions with small support, and compares the inventories of two-by-two submatrices before and after transposition. [Dimension-fourteen proof and exact replay](dimension14/README.md) · [Order thirteen](dimension13/README.md) · [Orders through twelve](split-enumerators.md)

The intermediate order-fifteen argument, under the failure assumption, forces at least 54 five-element circuits, at least 43 split two versus three, and evaluation-code minimum distance at least eight. The strengthened counting system still admits an exact rational point with zero full-support count. [Dimension-fifteen results and replay](dimension15/README.md)

## Other partial arguments

* At n=2^(p−2)+1, every presentation of a counterexample by complementary bases requires a row pair proportional up to coordinatewise signs. The two sign classes must each contain at least three positions. At n=2^(p−2)+2 the pair is still forced, with a descent available for a small sign class. Over F₅, invertibility of the entrywise square of A or its inverse suffices through dimension 11. [Proof from the permanent-rank recurrence](boundary.md)
* In every dimension, a matrix differing from an invertible monomial matrix by rank r has a nowhere-zero point if q ≥ 2r+1. [Proof by conditioning on the rank-r image](low-rank.md)
* A least-dimensional counterexample admits no partition of its labelled forms into two proper spans meeting in a line. [Proof by gluing functionals](separation.md)
* Over F₅, a partial assignment extends across a fresh coordinate whenever it completes at most three rows with nonzero slope in that coordinate. The Lean development checks the adaptive iteration and a matrix extension with three new rows. [Lean source](lean/SparseColumn.lean)

## Reproduction and verification scope

Run the following in this directory with Python 3.8+ and Lean 4.19.0 (standard library only).

```sh
python3 split_certificate.py
python3 verify_split.py
python3 verify_relaxation.py
python3 short_pairs.py
python3 check.py
python3 basis_search.py
lean -DwarningAsError=true lean/SparseColumn.lean
(cd lean && lean -o SplitWeights.olean SplitWeights.lean && LEAN_PATH=. lean -DwarningAsError=true SplitCertificate.lean)
```

The program check.py compares complementary-permanent bilinear forms with direct permanents on 5,625 instances and exercises the structural tests on invertible I+cJ examples of orders 9–11. The basis-search script constructs a nine-dimensional matrix for which both original presentations pass the signed-pair tests. Exchanging one input and output form removes every signed pair. The script also finds and multiplies out a witness in the original coordinates. The output columns of check.py are n, c, number of signed pairs, and whether the inverse has nonsingular entrywise square. Lean checks `AJT.solveStages` and `AJT.extendMatrix` with `propext` only. It uses arithmetic on Fin 5. The [split certificate](lean/SplitCertificate.lean) independently computes the three integer bounds by Lean kernel reduction and proves the bound for entries represented with a common positive denominator. Run the Lean checks with 4.19.0. The [formal graph transform](lean/GraphTransform.lean) proves the split MacWilliams identity for the actual weight counts of every rectangular F₅ matrix and its transpose. The [table comparison](lean/CoefficientBridge.lean) identifies its coefficients with the certificate formula through dimension thirteen. The geometric descent and its application to the support exclusions are proved in prose. The full finite-field conjecture and the deduction of the bounded theorem from the matrix statement remain outside the current Lean verification. The order-fourteen arithmetic, matrix transform and block classification also have [Lean checks](dimension14/README.md#lean-419-replay). The dimension-thirteen certificate numerator is independently kernel-checked in 42 parts, with no axioms in the joined equality. The replay is documented in the [order-thirteen proof](dimension13/README.md). The embedded [certificate data](lean/SplitWeights.lean) can be regenerated with `python3 lean/emit_split.py certificates/n10.json certificates/n11.json certificates/n12.json`.

The earlier dimension-fourteen rational point survives the previous histogram moment tests. Its dual column pair on four coordinates violates the uniform-restriction result. [Geometric exclusion](dimension14/geometry.md) The row-pair and square tests are necessary conditions for failure. Passing them supplies no counterexample certificate. A further argument would need to dispose of such configurations or explicitly check every torus input of an invertible candidate. These notes and checks were developed with OpenAI Codex. No priority is asserted for the partial criteria.
