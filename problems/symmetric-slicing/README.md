# Two extra points in symmetric slicing

**The sharp cube conjecture remains open.** This study separates the question of which body is best from the question of whether a nonuniform density can do better.

[Entropy paper · 24 pages](same-dimension.pdf) · [Geometry paper · 12 pages](cells.pdf) · [Full study](two-extra-points.pdf) · [Proof status](HANDOFF.md) · [Lean statements](formal/README.md) · [Download all files](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/symmetric-slicing/two-extra-points.zip)

## Why two extra points?

<img src="demo/acceptance.svg" width="326" alt="A symmetric quadrilateral in a clipped square. Both orange points lie inside the hull of the two blue points and their reflections.">

Draw four independent points in a square. Reflect the first two through the center to make the blue quadrilateral. Keep that pair if both orange points land inside. Each extra point contributes one factor of area, so acceptance weights the pair by the **square of its determinant**.

For the dashed octagon, the accepted pair lands in the trap with probability **53.93%**. Four fresh independent points land there with probability **58.62%**. [Move the points in the offline experiment](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/symmetric-slicing/demo/two-points.html) or [check the calculation](two-extra-points.pdf#page=3).

In dimension $d$, take $d+2$ independent points in the centered unit cube. Accept the first $d$ when both others lie in the convex hull of those $d$ points and their negatives. The acceptance probability is $1/(3^d d!)$. For an origin-symmetric convex trap let $K$ be its intersection with the cube and $U_K$ the uniform law on $K$. The [exact ratio](formal/README.md) is

$$
\frac{\Pr(\text{all accepted points lie in the trap})}
     {\Pr(\text{all }d+2\text{ fresh points lie in the trap})}
=\frac{12^d\det\operatorname{Cov}(U_K)}{|K|^2}.
$$

**Could the ratio exceed one?** Every symmetric convex body can be scaled into the cube without changing the ratio. A violation by a factor $r>1$ would give a violation by $r^k$ for a single determinant on the $k$-fold Cartesian product. A uniform sublinear upper error in the logarithm therefore suffices for the exact sign.

## What the papers establish

| Result | Scope and proof |
| --- | --- |
| Minimizing entropy reduces to uniform laws in the same dimension. | [Theorem 6.1](same-dimension.pdf#page=14) covers every sufficiently large dimension, including some Rényi orders above one. The threshold is unknown. |
| The cube bound holds for lattice Voronoi cells through dimension 57 and weighted unimodular zonotopes through 58. | [Theorem 1.1](cells.pdf) uses the rank-57 moment bound in [Laarhoven, Theorem 19](https://hexagonmath.org/pdf/2612.01886v3#page=22). The geometric result includes all weighted graphical zonotopes on at most 59 vertices, with equality only for trees after simplification. |
| The cube bound and linear stability hold for surjective linear images of independent symmetric log-concave variables. | [Proof](two-extra-points.pdf#page=36) after whitening, in total variation and quadratic Wasserstein distance. Projecting a uniform sample and sampling uniformly on a projected body are different operations. |
| Other comparisons | [Radial Rényi minimizers](two-extra-points.pdf#page=19) · [Universal lower bound](two-extra-points.pdf#page=43) · [Projections with fixed codimension](two-extra-points.pdf#page=77) · [Moving sections](two-extra-points.pdf#page=90) |

Let $H_p(f)=h_p(f)-\tfrac12\log\det\operatorname{Cov}(f)$ be Rényi entropy after whitening, with $h_1$ the Shannon entropy. Let $b_d$ be the minimum of $H_1$ among uniform laws on origin-symmetric convex bodies in dimension $d$. For $X$ of density $f$, write $W=\log(\|f\|_\infty/f(X))$. The entropy paper proves that for some absolute $c>0$, in every sufficiently large dimension and for every even log-concave density,

$$
H_p(f)\ge b_d+c\frac{\mathbb E W+\operatorname{Var} W}{d+2},
\qquad 0\le p\le 1+\frac{c}{d+2}.
$$

The proof tracks the heights of density levels. When two leading terms cancel, a limiting gamma variable has **integer shape**. The integer counts the dimensions of a projection on which the density becomes exponential in a norm. [The limit theorem](same-dimension.pdf#page=15) gives a strict gap, and [the stability theorem](same-dimension.pdf#page=21) identifies a nearby uniform law at the same covariance. Its shape need not be known.

## One unknown constant controls entropy and capacity

Put $b_*=\inf_d b_d/d$. The proved range is $1.23068853\le b_*\le\tfrac12\log12\approx1.24245332$ in nats. The [sharp infimum of $H_p/d$](two-extra-points.pdf#page=16) over all dimensions is $b_*$ through order one and $b_*-1+\log(p)/(p-1)$ for $p>1$, with limit $b_*-1$ at infinity. The conjecture specifies the still unknown value of $b_*$.

For [additive noise at matched covariance](two-extra-points.pdf#page=42), the supremum over dimensions and powers of the gain over Gaussian noise is $\tfrac12\log(2\pi e)-b_*$ nats per coordinate, between about **0.2546 and 0.2716 bits**. Dependence alone guarantees no fixed positive gain. For the independent-source class in the table, rotated cubes are optimal at whitened power at least four per coordinate.

[<img src="demo/capacity.svg" width="695" alt="Capacity of a rotated square compared with Gaussian noise. The gap to its limiting gain shrinks rapidly as power increases.">](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/symmetric-slicing/demo/capacity.html)

[Download the offline calculator](https://github.com/nazeeh111/open-mathematics/raw/refs/heads/main/problems/symmetric-slicing/demo/capacity.html) · [Finite-power proof](two-extra-points.pdf#page=95) · [Why two channel comparisons fail](audit/noise.md)

## Reproduce and audit

These are AI-assisted research drafts with bounded independent AI checks. They have not undergone external peer review. The [source audit](audit/sources.md) identifies preprint dependencies. The [review record](audit/reviews.md) describes corrections. [Exact certificates and simulations](audit/experiments.md) have separate scopes.

~~~sh
python3 -B experiments/check.py
~~~

Use Python 3.10 or later. Add `--full` for the full zonotope enumeration, `--numerical` with NumPy and SciPy for diagnostics, or `--demo` with Node for the two HTML controllers. For a fresh replay of the 20 Lean modules with the pinned toolchain and mathlib, use a new output directory.

~~~sh
cd formal
lake exe cache get
python3 -B replay.py --keep-build ../lean-checked
~~~

The [118 axiom reports](evidence/lean.txt) and [statement audit](formal/README.md) cover the trapping law, amplification and selected steps in the papers. The full analytic proofs remain outside Lean.

Build all three papers from the study directory with pdfLaTeX.

~~~sh
cd paper
for pass in 1 2 3
do
  for paper in same-dimension cells main
  do
    pdflatex -no-shell-escape -halt-on-error "$paper.tex" || exit 1
  done
done
~~~

[Return to Open Mathematics](https://github.com/nazeeh111/open-mathematics)
