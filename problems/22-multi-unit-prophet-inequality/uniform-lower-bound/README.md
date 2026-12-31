# A uniform lower bound for adjacent prophet ratios

**Correction, 31 December 2026.** The historical second rectangle program read part of its left extension before filling it. Use the [corrected archive](../horizon-comparison/arxiv.tar.gz) for a new replay. The [exact counterexample to the old local calculation](../horizon-comparison/correction.md) explains the error. Recomputing the stronger proof changed 323 upper bounds and preserved its conclusion. The first program is unaffected. The earlier files and records below are retained for comparison.

[Preprint](reach.pdf) · [LaTeX](reach.tex) · [arXiv source archive](arxiv.tar.gz) · [Verification, scope and contributions](review.md)

Let $v_{k,n}$ denote the infimum over known i.i.d. nonnegative laws of finite positive mean of the optimal expected reward for $k$ selections divided by the expected sum of the largest $k$ observations. Theorem 1.1 gives

$$
v_{k,n}-v_{k,n+1}>\frac{1}{400n}\sqrt{\frac{k}{(n+1)(n+1-k)}}\qquad(1\le k\le n).
$$

Each infimum allows a different law. The proof strengthens the coefficient in the [stopped-moment comparison](../stopped-moment/) and gives a corresponding correction above the all-horizon infimum.

## Proof and checks

* Section 2 fixes a calibrated policy at the longer infimum. Its stored deletion probability is common to the two rows of a decision at the same history. The reward comparison holds for every eligible shorter law.
* Section 3 proves the bound at all two-choice horizons, using one charge at interior and forced visits. Section 4 treats small capacities, small rejection budgets, many selections and large effective size. The [Lean application](anc/Check.lean) covers these ranges.
* Section 5 shows why a proposed estimate based on the cutoff alone fails at $k=5$, $n=21$. A charge recovers the bound. This failure concerns the method of proof. The direct test at this pair gives a strict drop between the original infima.
* Sections 6 and 7 use [21,118 rectangles](anc/rectangles.txt) and [58 regions](anc/bands.txt) for the remaining pairs. The [replay files](verified/) record two implementations. These computations are outside Lean.
* Section 9 identifies the cost error that a nondecrease would require. Corollary 9.3 gives a separate [finite reduction](anc/ends.py) using only the outer ranges and earlier results. Its maximum selection budget is 22,495 and its maximum longer horizon is 127,550.

## Direct checks of the infima

The [independent law test](audit/finite.py) uses the [earlier finite inputs](../ordered-cuts/finite-search/) and works from the original probability problem. It gives a universally valid shorter policy guarantee and an explicit longer law for each of [162 adjacent comparisons](verified/finite.txt). Run `python3 -I -B audit/finite.py` in this repository directory. With `--single`, the [same 162 comparisons](verified/single.txt) require only the shorter record for each pair. These additional checks are separate from the proofs of the two general cost bounds.

## Reproduction

Extract the archive into an empty directory. Run these commands from that directory with Python 3, pdfLaTeX and a C++17 compiler supporting signed 128-bit integers and sanitizers for signed overflow and shifts. Keep Python assertions enabled.

```sh
for pass in 1 2 3
do
    pdflatex -halt-on-error -no-shell-escape reach.tex
done
sh anc/replay.sh
```

The [replay](anc/replay.sh) builds fresh executables in a new temporary directory. It generates both sets of upper bounds before running the assembly tests. The two full calculations can take considerable time. For a quick check of the recorded outputs from the repository, run

```sh
python3 -I -B anc/check.py anc verified/rows.txt verified/regions.txt
python3 -I -B anc/alternate/independent.py anc verified/second-rows.txt verified/second-regions.txt
python3 -I -B audit/assembly.py
```

These short commands check the numerical conclusions and coverage given the computed rows. The full replay is needed to regenerate and check the local bounds.

For the formal results run `sh anc/verify.sh` from the extracted archive with Lean 4.19.0, Lake and the pinned Mathlib dependencies. This verifies the source inventory and the affine tables and builds the project before testing the direct applications. For the exact statement see [ReachComplete](../monotonicity/lean/Prophet58/ReachComplete.lean). To regenerate the submission archive from this directory in the repository, run `python3 -I -B audit/package.py /tmp/reach.tar.gz`.
