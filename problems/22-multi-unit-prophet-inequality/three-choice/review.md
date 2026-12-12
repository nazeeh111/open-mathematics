# Verification record for three selections

The [article](three.pdf) proves a statement about two infima for each pair. The lower bound at the shorter horizon must hold for all laws. The longer upper witness used in the finite calculation may be a limit of ordinary laws. An example showing an increase for a single distribution or transformation is insufficient for a violation.

## Shortening and the analytic range

The first internal reviews examined the policy reduction, the probability and cost of the skip, the coverage and reward calculation, and the upper table and integer arithmetic separately. The transfer uses the full binary decision history, without conditioning the new policy on which side of the shared separator a comparator belongs to. No branchwise calibration is assumed.

The beta transport requires at least two rejections. The text now states that restriction in Section 2. The compact-law approximation used at four draws only requires bounded body values and a positive escape. The four-draw comparison itself was checked directly against the three-draw value of one.

* [lower.py](lower.py) checks the minimum rate and the initial slope explicitly. It uses the full exponential error allowance, including the initial rounding. Its bounds before the final analytic allowances are 1.1442544081 for the reward integral, 0.873930265 for the initial slope, 0.873928594 for the coverage ratio on the stated grid and 0.690142 for the derivative test.
* [upper.cpp](upper.cpp) produces a root of 29.970983151. The independently written [grid check](audit/grid-check.cpp) takes the generated levels, compares all pairs of the 1,681 original actions and uses the resulting price intervals to test all 43,308,000 endpoint and slope inequalities. The minimum slack was zero. The slopes are between zero and one and the minimum slot difference is $-1$.
* [interpolation.py](audit/interpolation.py) checks 6,516 rational examples of the mixed step, including 5,184 time crossings, 3,356 spatial crossings and 2,172 clipped actions. The examples support the analytic argument, which covers arbitrary steps $0<h\le1/9000$.
* [coverage.py](audit/coverage.py) uses decimal divided differences of the triangular matrix functions and gamma moments. It finds a minimum continuous ratio near 0.87392859499, and separately tests the finite policy at 9,000, 9,001 and 9,200 draws. These diagnostics use an alternative calculation. The rigorous bounds use the integer and rational method of Section 5.

The conservative margin at $N=9000$ in the proof is $278684113/28125000000>0.009$ in units of $mg$. The conversion to the ratio drop uses $m(N-1)\le N^2$.

## Integer comparisons

All 32 inclusive blocks exited successfully. The run used [search.cpp](search.cpp) for 4 through 5,200 in blocks of up to 400 steps and [fast.cpp](fast.cpp) for 5,200 through 9,000 in blocks of 200 steps. Each proposal went through [proof.hpp](proof.hpp). The join checked all 31 overlaps and the comparison at four draws. A separate rational check verified each interval intersection, all 8,997 adjacent comparisons including $r_3=1$ and the table in the paper.

In the saved outputs the smallest difference between a shorter lower endpoint and a longer upper endpoint is $5833178990/2^{61}$ from 8,999 to 9,000 draws. The smallest scaled difference is $468011472370114400/2^{61}$ from 5,368 to 5,369. The SHA-256 of [bounds.txt](bounds.txt) is

```
ef58492dde4b18a5f3225579afd9398dcaadc990689718f6ef42ea7487aa2a22
```

The independent [rational checks](audit/finite.py) use the Bellman maximum and the full binomial count sum at ten horizons up to 55. They include direct enumeration of ordinary approximations at four and five draws. The [wide integer check](audit/wide.py) uses 175 fractional bits, chronological propagation of policy weights and separate bounds for the binomial terms. It passed 85,164 tangent endpoint tests at 5,200 and 9,000. Both small and large tests compare the stated bounds with independent calculations on the original witness. They sample the range covered exhaustively by the primary verifier. The audit also checks rejection of incomplete or conflicting inputs by the join. The optional partial report prints `None` if the largest horizon is absent.

The exact [overflow example](falsify.py) uses two pairs of ordered brackets on transformed probabilities. The longer lower bound for this law exceeds the shorter ratio by more than $6.28\cdot10^{-6}$. This refutes a proposed pointwise transfer only.

## Build and scope

The [Lean file](lean/Charge.lean) compiled against the pinned Mathlib checkout with warnings treated as errors. Its nine axiom reports list only standard Lean axioms. See the [scope statement](lean/README.md).

The [submission archive](arxiv.tar.gz) contains the LaTeX source with its inline bibliography, and the primary checks and their inputs in `anc/`. A fresh extraction compiled in three pdfLaTeX passes with shell escape disabled. The final log had no warnings or overfull or underfull boxes. All 16 pages were inspected as rendered images, with unchanged pages compared pixel for pixel against the inspected earlier build. The primary long-horizon checks, the example and selected finite ranges including both ends and the overlap of the search methods were replayed from the archive. The finite sweep used byte-identical source files and the same numerical seed data. The final archive removes one space at the end of the seed file. The input tokens, rechecked sample results, PDF and all 16 rendered pages were unchanged.

The independent reviews used fresh Codex contexts. They are internal mathematical and computational checks. The article has not undergone external peer review.
