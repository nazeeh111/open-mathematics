# A signed Gaussian correction for adjacent i.i.d. prophet ratios

**Update, 31 December 2026.** For the current formal reduction use [the new case lookup](../horizon-comparison/audit/cases.py). For the external comparison use the [corrected second calculation](../horizon-comparison/correction.md). The formal results here are independent of that program.

[Paper](skew.pdf) · [LaTeX](skew.tex) · [Self-contained source archive](arxiv.tar.gz) · [Lean application](anc/Check.lean) · [Verification and contributions](review.md)

For $1\le k\le n$, let $v_{k,n}$ be the infimum over known nonnegative i.i.d. laws of finite positive mean of the optimal online reward divided by the expected sum of the $k$ largest draws. Write $N=n+1$, $M=N-k$ and $D=\sqrt{kM/N}$.

For $D\ge25$ the paper proves

$$
Mn(v_{k,n}-v_{k,N})>0.0059D-0.144\ge0.00014D .
$$

The correction cancels a cubic term in the change of a Gaussian potential. A pair of nonnegative quantities keeps the potential above the terminal payoff on both branches of every decision. Together with earlier estimates this gives a [Lean proof](../monotonicity/lean/Prophet58/SkewFinal.lean) that

$$
v_{k,n}-v_{k,N}>\frac1{10{,}000n}\sqrt{\frac{k}{NM}}
$$

whenever $N\ge24{,}245$ or $M\ge23{,}603$. This holds for every capacity, with or without an independent random seed.

Theorem 8.1 reduces the universal weak comparison to 12,743,538 specified pairs, down from the 145,319,847 in the [rescaling paper](../rescaling/). This is a sufficient set of comparisons. Other estimates apply to some of its members. The [all-horizon proof](../uniform-lower-bound/) uses separate arithmetic programs for two general bounds on the deletion cost.

## Reproduction

Extract the source archive into an empty directory. Run the following commands there. The archive supplies its own source files and the version pins for the Lean project.

~~~sh
for pass in 1 2 3; do
  pdflatex -halt-on-error -no-shell-escape skew.tex || exit 1
done
sh anc/verify.sh
~~~

The Lean build uses Lean 4.19.0 and the pinned Mathlib dependencies. To repeat just the arithmetic, use Python 3 with its standard library.

~~~sh
for s in scalars squares cube alternate; do
  python3 -I -B "anc/$s.py" || exit 1
done
for s in encode count controls; do
  python3 -I -B "anc/$s.py" anc/lean/Prophet58 || exit 1
done
~~~

From this directory in the repository, substitute `../monotonicity/lean/Prophet58` for `anc/lean/Prophet58`. The [second polynomial check](anc/alternate.py) uses rational interpolation. The [pair counts](anc/count.py) fix the two coordinates in turn and compare the 79 intervals with the Lean function. See the [recorded outputs](verified/) and the [source inventory](audit/lean.sha256).

## Checking the finite set against the all-horizon proof

An additional [repository audit](review.md#how-the-two-cost-calculations-cover-the-finite-set) identifies the applicable cost tests for all 12,743,538 pairs. From this directory in the repository, with the Lean project built, run

~~~sh
(cd ../monotonicity/lean && lake env lean ../../skew-correction/audit/Families.lean)
python3 -I -B audit/residual.py
sh ../uniform-lower-bound/anc/replay.sh
~~~

The first command checks the partition and its counts. The second compares the domains and final inequalities with both sets of recorded outputs. The third recomputes the local bounds. This cross-check uses both papers and sits outside the standalone article archive.
