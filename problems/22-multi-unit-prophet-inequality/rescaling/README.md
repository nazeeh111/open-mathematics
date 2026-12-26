# Rescaling a deletion bound for multi-unit i.i.d. prophet inequalities

[Paper](rescale.pdf) · [LaTeX](rescale.tex) · [Self-contained source archive](arxiv.tar.gz) · [Lean application](anc/Check.lean) · [Verification and contributions](review.md)

For a known nonnegative i.i.d. law with finite positive mean, let $v_{k,n}$ be the infimum over laws of the ratio of the optimal online return to the expected sum of the $k$ largest of $n$ observations. Write $N=n+1$ and $M=N-k$. The paper proves

$$
v_{k,n}-v_{k,n+1}>
\frac1{10{,}000n}\sqrt{\frac{k}{(n+1)(n+1-k)}}
$$

for all $1\le k\le n$ in any of the following ranges.

* $N\ge58{,}616$ or $M\ge56{,}000$.
* $k\le4$.
* $5\le k\le2616$ and $M\ge B(k)$, with the 79 intervals for $B$ in the paper.

A change of time and space allows reuse of 26 [long-horizon splines](../long-horizons/). It removes 228,572,088 pairs from the [earlier finite reduction](../monotonicity/lean/MARGINS.md). The new set contains 145,319,847 pairs before using other bounds. The [all-horizon argument](../uniform-lower-bound/) gives a larger coefficient with two additional cost calculations outside Lean.

## Reproduction

Extract the source archive into an empty directory. Run the following commands there. The archive supplies its own source files and the version pins for the Lean project.

~~~sh
for pass in 1 2 3; do
  pdflatex -halt-on-error -no-shell-escape rescale.tex || exit 1
done
sh anc/verify.sh
~~~

The Lean build uses Lean 4.19.0 and the pinned Mathlib dependencies. To repeat just the arithmetic, use Python 3 with its standard library.

~~~sh
python3 -I -B anc/check.py
python3 -I -B anc/alternate.py
python3 -I -B anc/controls.py
~~~

The [integer checker](anc/check.py) compares the parameters with the table declarations in the extracted project. From this directory in the repository, supply the extra argument `--library ../monotonicity/lean` for the same check. The [rational checker](anc/alternate.py) uses a separate sweep of rejection budgets. The [input tests](anc/controls.py) perturb the tightest row and the coverage conditions. See the [recorded outputs](verified/) and [source inventory](audit/lean.sha256).
