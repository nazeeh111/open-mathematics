# Comparing individual laws across horizons in the i.i.d. prophet problem

[Preprint](transport.pdf) · [LaTeX](transport.tex) · [arXiv package](arxiv.tar.gz) · [Verification and contributions](review.md)

Fix $1\le k<n<N$, let $\lambda=(n-k)/(N-k)$, and write $H$ for the integrated upper quantile. At the shorter horizon take the mean-one law with probabilities $c,1-2c,c$ at $0,1,2$ respectively. At the longer horizon require the same mean, the same expected top-$k$ sum and the bound

$$
H(x)\le x+c[x+\lambda(1-x)]\qquad(0\le x\le1).
$$

For all sufficiently small positive $c$ there is a three-point output, and **every** eligible output has larger online reward by at least $(1-\lambda)c/2$. The paper also gives the first-order term and applies the obstruction to positive linear transformations including beta splitting. The [Lean theorem](../monotonicity/lean/Prophet58/EnvelopeComplete.lean) gives the simultaneous strict comparison for arbitrarily small positive $c$, with the same margin and existence of an eligible output.

A second transformation preserves the prophet's excess over $k$ per available rejection. For a specified family of three-point inputs, the sign changes in the regime $n-k\asymp\sqrt{n\log n}$. Theorem 1.2 determines the sign of the supremum for bounded offsets separated from its real center. The [table](verified/balanced.txt) encloses ten differences. Its [independent check](audit/recompute.py) starts from the printed rows.

These are comparisons of individual laws. The [proof of strict decrease](../monotonicity/) takes an infimum separately at each horizon.

## Reproduction

Extract the [source archive](arxiv.tar.gz). It contains the paper and the proof sources. The exact arithmetic checks use Python's standard library. The Lean project uses Lean 4.19.0 and a pinned Mathlib revision. The first Lake build can download dependencies.

~~~sh
python3 -I -B anc/ordinary.py
python3 -I -B anc/balanced.py
sh anc/verify.sh
for pass in 1 2 3
do
  pdflatex -halt-on-error -no-shell-escape -interaction=nonstopmode transport.tex
done
~~~

From the repository copy of this directory run the following commands to recompute the table by a different formula, test the checker with modified applications, and reproduce the archive.

~~~sh
python3 -I -B audit/recompute.py
python3 -I -B audit/direct.py
python3 -I -B audit/package.py rebuilt.tar.gz
cmp rebuilt.tar.gz arxiv.tar.gz
~~~

[Direct statements](anc/Check.lean) · [Proof source inventory](audit/lean.sha256) · [Shared Lean project](../monotonicity/lean/)
