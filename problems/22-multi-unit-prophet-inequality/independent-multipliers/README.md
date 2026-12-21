# Independent multipliers in the deletion comparison

[Preprint](split.pdf) · [LaTeX](split.tex) · [arXiv source package](arxiv.tar.gz) · [Verification and individual contributions](review.md)

For $N=k+M$ independent draws, a policy at the longer infimum can be used to select at most $k$ of the first $N-1$ draws of any eligible shorter law. At each binary history the split between decisions before and after deletion can be chosen by a multiplier. Theorem 2.1 charges the exact layer shortfall of this comparison to the shorter mean.

* Proposition 3.1 gives a convex order test. The class giving zero shortfall is described by an integral inequality. A second-moment test fails at $k=2$, $M=3$.
* Theorems 1.1–1.3 optimize the limiting cost as both budgets diverge. The independent multiplier improves on the beta split of the [cutoff comparison](../cutoff-constraints/). The transfer still loses precision relative to the [sharp one-step limit](../sharp-differences/).
* Theorem 9.1 characterizes asymptotically optimal sequences with the shortfall charged. The second moment can diverge because of rare large removals.

The [finite application](anc/Check.lean) in Lean 4 proves the comparison for continuous splitting profiles and the two-choice obstruction. The beta-prime kernel, convergence and optimization are proved in the paper.

## Reproduction

From this directory run the two independent rational checks.

```sh
python3 -I -B anc/check.py
python3 -I -B anc/alternate.py
```

Extract the archive in a fresh directory to repeat the paper build and application. Use pdfLaTeX and Lean 4.19.0 with the included Mathlib manifest. The standard Mathlib cache may be used.

```sh
for pass in 1 2 3
do
  pdflatex -halt-on-error -no-shell-escape -interaction=nonstopmode split.tex
done
sh anc/verify.sh
```

The common Lean project is [here](../monotonicity/lean/). The archive includes all 77 local modules imported by this application.
