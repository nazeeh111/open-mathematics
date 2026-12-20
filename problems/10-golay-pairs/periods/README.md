# Signed reductions of Golay congruences

[Preprint](periods.pdf) · [LaTeX](periods.tex) · [arXiv source](periods-arxiv.zip) · [Problem](../README.md)

Suppose $X,Y$ are binary rows of length 170 with cancelling aperiodic autocorrelations. Set $C=(X+Y)/2$ and $E=(X-Y)/2$. For either $d=5$ or $d=17$, take any pair $(P,Q)$ of integral Laurent polynomials such that $d\mid CQ-EP$ coefficientwise.

* For each $k\ge151$ and $\sigma=\pm1$, reduce both polynomials modulo $z^k-\sigma$. Unless both images vanish, the sum of the squares of their coefficients in degrees $0,\ldots,k-1$ is at least $2d$.
* If the original coefficient energy is $3d$, the largest nonzero positive lag of their combined autocorrelation is at most 150. The two rows may have larger span.

Theorem 2.3 applies at arbitrary length and every divisor of the half-length. Beyond twice the span of the disjoint ternary column, a vector of mass one exists in the signed reduction exactly when one exists in the Laurent module. The finite argument uses this for the tail of the period range. A reduction here means the image of the **whole Laurent module**. The result leaves existence at 170 open.

## Check the computation

Start in this directory with Python 3.10 or later, assertions enabled. The parent directory supplies [golay_support.py](../golay_support.py) and [sign_lift.py](../sign_lift.py). A new traversal needs a C++17 compiler with unsigned 128-bit integers. Set `CXX` in the shell to override the compiler.

~~~sh
python3 -B check.py
python3 -B check.py --full
~~~

The first command checks the archived records and recomputes all terminal tests. The second also builds and runs four traversals in new temporary directories, including every group with no survivors. Exhaustiveness of a negative group depends on the algorithms and their execution. A table of counts alone cannot establish it.

| Periods | Groups | Templates | Tests of starts | Covers or sets | Passing records | Distinct masks |
|---|---:|---:|---:|---:|---:|---:|
| 167–338 | 688 | 3,496,514 | 120,147,146 | 1,566,251 | 522 | 299 |
| 151–166 | 64 | 121,983 | 19,379,358 | 52,056 | 17 | 872 |

Each group is a period and one of four families of sets of five residues. The two ranges share four masks. Among the 1,167 distinct masks, 310 are nonunits and 857 fail the ordinary polynomial identity of Lemma 5.1. That identity follows from the original unwrapped binary lag sums. In particular this computation does not exclude periodic Golay pairs of length 170.

### Periods 167 through 338

[covers.cpp](covers.cpp) chooses lifts of translates and tests the parity of the distances in the two parts of the second factor. [replay.py](replay.py) checks all successful records and reconstructs their normalized first masks. [The second search](audit/independent.cpp) generates the shapes using distance parities, maintains incidence lists and tests the column span of changes in directed distances. [The comparison](audit/compare.py) checks the 688 groups, multiplicities and terminal tables. The two searches have different node counts.

[Main records](records/covers.txt) · [Second traversal](records/independent.txt) · [Terminal masks](records/masks.tsv)

A summary line gives the period, family, number of templates, number of lifted starts, number of viable templates, visits, covers and passes. The family labels 3, 4, 7 and 5 indicate a triple, an antipodal four, an order-seven four and a single part respectively. A success records the period, size of the larger part, five sites with this part first, seventeen starts and the first 85 bits of the normalized mask in increasing index order. The terminal table gives both full masks in hexadecimal, with the low bit at position zero, and the rejection reason. A dash marks an undefined partner.

### Periods 151 through 166

[collisions.cpp](collisions.cpp) tracks parity on reflected pairs of residues and a bound on cancellations in the orbits with one original mirror pair. [collisions.py](collisions.py) checks the charge with the actual repeated start, where present, then lifts the agreement masks. The second search in [alternate.cpp](audit/alternate.cpp) chooses an odd subset covering a parity equation in one step. It uses the total number of contributions to the regular orbits. [compare_short.py](audit/compare_short.py) checks group totals other than traversal-dependent visits, and compares all successful paths with multiplicity. [verify.py](audit/verify.py) uses binary elimination for the lifts and finite-ring powering for the terminal inverses.

[Main records](records/collisions.txt) · [Second traversal](records/alternate.txt) · [Lifted masks](records/lifts.tsv)

The summary fields after period and family give templates, starts, sets of size fifteen, node visits, sets of either size and successes. In a success the last field gives the repeated start, or $-1$ for a set of seventeen. It is preceded by the list of single starts. The initial fields and the terminal file use the same conventions as above.

[Small controls](audit/controls.py) include all 128 ordered length-ten pairs from direct autocorrelation sums, both product orientations and 6,144 signed norm tests. The lift checker uses all 32 pairs normalized to start with plus signs and all lengths six through nine for both fold signs. Of these 256 tests, 32 strictly decrease the sum of absolute values. [Boundary tests](audit/edge_checks.py) cover 3,060 lifts of synthetic length-170 words, eight fixed orbits and 16 inconsistent projections.

## Formal verification

[SignedFactor.lean](SignedFactor.lean) checks the constant norm of a mass-one reduction and the two factor identities, starting from the ordinary binary hypotheses and a congruence solution with projected mass one. The theorem `SignedPeriod.from_binary` states the equalities modulo the binomial as divisibilities of Laurent polynomials. The formal proof uses only `propext`, `Classical.choice` and `Quot.sound`. The long-period argument, classification of templates, finite searches and terminal comparisons remain outside Lean.

Use Lean 4.19.0, [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) and [the build order for the spectrum lemmas](../spectra/README.md). Copy `SignedFactor.lean` into the same build directory and run the following there with the same `LEAN_PATH`.

~~~sh
lean -j1 -s 65536 -DwarningAsError=true -o SignedFactor.olean SignedFactor.lean
~~~

## Paper and credit

Extract the source package in an empty directory and run `pdflatex -no-shell-escape -halt-on-error periods.tex` three times. All references are included in the source. The distributed PDF was built from the unpacked source. All thirteen rendered pages were inspected.

Nazeeh Abdul-Hadi developed the research framework, directed the investigation and specified verification and publication requirements. OpenAI Codex developed the proofs, programs and formalization and prepared the preprint. Separate Codex reviews supplied both second traversals and direct checks on short binary pairs. No external referee report is claimed.
