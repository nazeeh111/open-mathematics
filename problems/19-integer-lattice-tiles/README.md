# A strict surface-area gap for convex integer lattice tiles

**Novaga and Song's fixed-lattice question has a negative answer.** Let $K_n$ be a convex body whose translates by $\mathbb Z^n$ cover $\mathbb R^n$ with pairwise disjoint interiors. Let $B_n$ be a ball of equal volume. Every such sequence satisfies

$$
\liminf_{n\to\infty}
\frac{\mathcal H^{n-1}(\partial K_n)}{\mathcal H^{n-1}(\partial B_n)}
\ \ge\ \sqrt{2+4I}\ >\ \sqrt2.
$$

Here $v=(2\pi e)^{-1}$, $q(b)=\Pr(|N(0,b)|\le 1/2)$ with variance $b$, and

$$
I=\int_0^\infty -\log q\left(\frac{v}{1+r}\right)\,dr.
$$

The bound is approximately **1.436813**. Positivity of the integral alone gives the strict inequality.

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Source package](paper-source.tar.gz) · [Lean theorems](lean/SurfaceRatio.lean) · [Verification](lean/README.md)

## Why fixing the lattice matters

Folding each integer coset into the centred cube increases a radial Gaussian density. Thus at every fixed variance $b>0$ even the best choice of centre gives the tile Gaussian mass at most $q(b)^n$. Applying the estimate at the posterior mean of a uniform point in the tile, at each noise level, gives an entropy penalty. Integrating along the heat flow bounds the probability that the information of a noisy point is small.

The paper gives two ways to turn this probability bound into a perimeter estimate. Section 4 uses Novaga and Song's Gaussian comparison. Section 5 pairs the two sides of each interface between neighbouring tiles. Translations preserve the interface measure and reverse the normals. Averaging in log variance removes bounded derivative terms. This second proof also covers facets shared in pieces with several neighbours.

The [Lean proof](lean/SurfaceRatio.lean) follows Section 5. The theorem `integer_tile_gap` takes only the tiling hypotheses on the sequence. It constructs the comparison ball in every dimension and proves the lower bound for each real number below $\sqrt{2+4I}$. The theorem `no_equal_volume_balls` allows arbitrary ball centres and rules out convergence to $\sqrt 2$. See the [expanded statement](lean/Acceptance.lean), [verification guide](lean/README.md) and [build and kernel log](lean/axioms.txt).

## Source and scope

The original question is [Question 15 in v2](https://arxiv.org/pdf/2611.34898v2#page=20), numbered [16 in v1](https://arxiv.org/pdf/2611.34898v1#page=20). Novaga and Song obtain the asymptotic factor $\sqrt2$ among convex tiles of volume one when the lattice can vary. Their result on projections of integer tiles concerns another geometric quantity. The present result leaves the optimal fixed-lattice constant and [Naor and Regev's question about an $O(\sqrt n)$ upper bound](https://arxiv.org/pdf/2301.02862#page=1) undetermined.

The [earlier manuscript and checks](https://github.com/nazeeh111/open-mathematics/tree/62330fde94969b2b1e95459d97682b2e781e614c/problems/19-integer-lattice-tiles) used one variance and gave $1.41912764\ldots$. Keeping the full integral strengthens that estimate. This manuscript is an unrefereed preprint.

A search on 20 December 2026 located [*The sharp asymptotic constant for spherical cubes*](https://isitsolved.com/journal/2612.01584/the-sharp-asymptotic-constant-for-spherical-cubes), posted on 17 December. It cites the earlier result and claims the stronger lower bound $2\sqrt{\pi/e}$, with a matching construction when convexity is dropped. The posting lists no independent review or machine verification. Its claim is separate from the Lean proof here.

## Reproduction

Extract the source archive and run `tectonic paper.tex`, or run `pdflatex paper.tex` twice. From this directory, run the following with standard-library Python.

```sh
python3 -B enclose.py
python3 -B check.py
```

[enclose.py](enclose.py) uses outward rounding, rational bounds for the one-dimensional Gaussian and composite midpoint and trapezoidal sums. The numerical enclosure is

$$
1.436812542 < \sqrt{2+4I} < 1.436812812.
$$

The program is included as `anc/enclose.py` in the archive. [check.py](check.py) reproduces earlier calculations for the interval and 325 rational shears. The [Voronoi pullback](pullback.md) and [ball overlap](packing.md) arguments are retained for comparison.

## Cite

```bibtex
@misc{AbdulHadi2026IntegerLatticeTiles,
  author       = {Nazeeh Abdul-Hadi},
  title        = {A strict surface-area gap for convex integer lattice tiles},
  year         = {2026},
  howpublished = {Unrefereed preprint, all-scales estimate},
  url          = {https://github.com/nazeeh111/open-mathematics/tree/main/problems/19-integer-lattice-tiles}
}
```

## Publication record

The mathematical statements and proof files are identical in the repository and preprint editions. The preprint edition includes the following paragraph immediately before the bibliography. It records the research tools used to produce this work.

~~~tex
\paragraph{Research tools.}
OpenAI Codex assisted in developing the R\'enyi entropy and interface arguments,
writing the Lean proofs, checking the numerical estimate and preparing
the manuscript.
~~~
