# Affine bounds for the first twelve steps

[Preprint](affine.pdf) · [LaTeX](affine.tex) · [arXiv package](arxiv.tar.gz) · [Verification and contributions](review.md)

At every integer capacity $k\ge1$, each of the first twelve additional observations strictly lowers the infimum of the optimal online reward divided by the expected top-$k$ sum. With $M=T+1-k$ and $D^2=kM/(T+1)$, the quantitative comparison is

$$
v_{k,T}-v_{k,T+1}>\frac{D}{400MT},\qquad k\le T<k+12.
$$

Each horizon has its own infimum over known nonnegative i.i.d. laws with finite positive mean. The paper also sums the estimate over any subinterval of these twelve steps. Its proof uses affine functions below upper samples of the cost of deleting one observation. The same samples work for intervals of capacities, including intervals with no finite upper endpoint.

## Reproduction

Extract the [source archive](arxiv.tar.gz) in a new directory. Run these commands there with Python 3.8 or later, Lean 4.19.0 with the specified Mathlib revision, and pdfLaTeX. Lake can download the pinned dependencies on the first run. The Python programs use the standard library.

~~~sh
python3 -I -B anc/generate.py
python3 -I -B anc/read.py
sh anc/verify.sh
for pass in 1 2 3
do
  pdflatex -halt-on-error -no-shell-escape -interaction=nonstopmode affine.tex
done
~~~

[The generator](anc/generate.py) takes its intervals from [plan.txt](anc/plan.txt). The [separate reader](anc/read.py) decodes the actual integers in the Lean sources and tests the comparisons in rational arithmetic. The [application](anc/Check.lean) proves the adjacent and summed comparisons for deterministic decisions and for arbitrary independent private randomness. [Full proof entry](../monotonicity/lean/Prophet58/AffineComplete.lean) · [Shared project](../monotonicity/lean/)

From this directory in a checkout of the repository, the following commands run the additional [original-law checks](audit/laws.py), test required theorem names and regenerate the package against the [Lean source manifest](audit/lean.sha256).

~~~sh
python3 -I -B audit/laws.py ../ordered-cuts/finite-search
python3 -I -B audit/direct.py
python3 -I -B audit/package.py rebuilt.tar.gz
cmp rebuilt.tar.gz arxiv.tar.gz
~~~

The [general proof](../monotonicity/) and [sharper uniform estimate](../stopped-moment/) cover all horizons. This paper proves a larger coefficient on the stated interval.
