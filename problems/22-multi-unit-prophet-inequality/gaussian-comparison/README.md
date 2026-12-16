# A fourth-moment estimate for adjacent horizons

[Preprint](heat.pdf) · [LaTeX](heat.tex) · [arXiv package](arxiv.tar.gz) · [Verification and contributions](review.md)

Let $M=T+1-k$ and $D^2=kM/(T+1)$. For $D\ge50$ the [Lean theorem](../monotonicity/lean/Prophet58/HeatComplete.lean) gives

$$
MT(v_{k,T}-v_{k,T+1})>0.0069D-0.32\ge D/2000 .
$$

Here $v_{k,T}$ is the infimum of the optimal online reward divided by the expected sum of the top $k$ observations, taken separately at each horizon over known i.i.d. nonnegative laws with finite positive mean. The bound applies when both budgets are at least 5,000. The exact condition also allows smaller budgets on one side, for example $k=2501$ and $M=6252500$.

The size $D$ increases with $T$ at fixed $k$. The paper gives a lower bound on the gap above the limiting value by summing the displayed estimate. The constant term contributes an explicit harmonic sum. At $D\ge56$ the adjacent estimate improves the [uniform coefficient](../stopped-moment/) and at $D\ge169$ it exceeds $D/200$ in the same normalization. The [previous large-budget estimate](../large-budgets/) has the larger leading coefficient and becomes stronger for $D>71400$.

## Reproduction

Unpack the [source archive](arxiv.tar.gz) in a clean directory. Use the Python standard library, Lean 4.19.0 with the pinned Mathlib revision, and pdfLaTeX. The first Lake build can download dependencies.

~~~sh
python3 -I -B anc/constants.py
sh anc/verify.sh
for pass in 1 2 3
do
  pdflatex -halt-on-error -no-shell-escape -interaction=nonstopmode heat.tex
done
~~~

[The rational checks](anc/constants.py) include a case where a tempting fourth-moment bound fails. The [direct application](anc/Check.lean) uses the suprema over admissible online decisions and covers independent private randomness. [Lean source manifest](audit/lean.sha256) · [Shared project](../monotonicity/lean/)

From this repository directory, check the rejection of modified application files and reproduce the archive with

~~~sh
python3 -I -B audit/direct.py
python3 -I -B audit/package.py rebuilt.tar.gz
cmp rebuilt.tar.gz arxiv.tar.gz
~~~
