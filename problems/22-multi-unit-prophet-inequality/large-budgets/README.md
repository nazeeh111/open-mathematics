# A quantitative horizon comparison for large budgets

[Paper](bulk.pdf) · [LaTeX](bulk.tex) · [Submission package](arxiv.tar.gz) · [Verification](review.md) · [All capacities and horizons](../monotonicity/)

Let $v_{k,T}$ be the infimum of the ratio of the optimal online expected sum to the expected top-$k$ sum of $T$ observations. The infimum ranges over known nonnegative i.i.d. laws with finite positive mean. The law may differ at the adjacent horizons. Set $M=T+1-k$ and $D=\sqrt{kM/(T+1)}$.

**Theorem 1.1.** If $D\ge10^4$, then

$$
\frac{MT}{D}\left(v_{k,T}-v_{k,T+1}\right)>
\frac{71}{10000}-\frac{73}{5D}>\frac{1}{200}.
$$

The ratio decreases strictly from $T$ onward, converging to $L=\inf_{j\ge T}v_{k,j}$. Moreover,

$$
v_{k,T}>L+\frac{2\sqrt k}{200T(1+\sqrt{1-k/(T+1)})}.
$$

The [Lean proof](../monotonicity/lean/Prophet58/BulkComplete.lean) proves these bounds in the original product experiment. The argument works for every relative growth rate of $k$ and $M$. It uses no finite table from the general monotonicity proof.

**Theorem 1.2.** As both budgets tend to infinity, the lower limit of the scaled difference is at least $0.15515-\sqrt{7/(108\pi)}>0.0115$. This separate argument uses the [earlier growing-budget proof](../growing-budgets/) and a second rational computation of its lower bound. The formal proof covers Theorem 1.1.

## The two estimates

The longer problem supplies a policy calibrated at its exact infimum. The available gain is $C=k(1-v_{k,T+1})$. The cost $Z$ measures how often the policy still needs to remove a draw when all remaining draws become compulsory. The [transfer](../monotonicity/lean/Prophet58/Calibrated.lean) uses both quantities on one tree.

* The [boundary sum](../monotonicity/lean/Prophet58/BulkEdge.lean) telescopes against a quadratic polynomial. The [stopped moment](../monotonicity/lean/Prophet58/BulkMoment.lean) gives $C/D>0.1515$.
* The cost estimate tracks the conditional probability of a terminal event and uses a concavity inequality. The [Gaussian construction](../monotonicity/lean/Prophet58/BulkGaussian.lean) and [piecewise quadratic construction](../monotonicity/lean/Prophet58/BulkRational.lean) both supply this inequality. [Backward induction](../monotonicity/lean/Prophet58/BulkWalk.lean) and the [pooled payment](../monotonicity/lean/Prophet58/BulkPool.lean) give $Z/D\le0.1444+14.6/D$.

## Reproduction

Use Python 3.8 or later and its standard library. The following commands run from this directory.

```sh
python3 -I -B anc/spline.py
python3 -I -B anc/limit.py
python3 -I -B ../growing-budgets/lower.py
python3 -I -B audit/package.py /path/to/output.tar.gz
```

The [package builder](audit/package.py) compares the 101 imported proof modules, the import file and the three configuration files with the [reviewed SHA-256 inventory](audit/lean.sha256). It checks that the 400 spline coefficients regenerate the Lean declaration exactly. Use a new file for the output.

Extract [arxiv.tar.gz](arxiv.tar.gz) into an empty directory. With Lean 4.19.0, Lake, the pinned Mathlib dependencies and pdfLaTeX available, run the following in the extracted tree.

```sh
sh anc/verify.sh
pdflatex -no-shell-escape bulk.tex
pdflatex -no-shell-escape bulk.tex
pdflatex -no-shell-escape bulk.tex
```

The [application file](anc/Check.lean) states the results using measurable acceptance events, arbitrary independent private randomness and the expected sum of the $k$ largest observations. The [scope and replay record](review.md) lists the checks of both mathematical results.
