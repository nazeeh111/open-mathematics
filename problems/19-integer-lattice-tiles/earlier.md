> Historical verification scope. This note describes the [earlier proof](https://github.com/nazeeh111/open-mathematics/tree/62330fde94969b2b1e95459d97682b2e781e614c/problems/19-integer-lattice-tiles). See the [current guide](README.md) for the new result.

# A strict surface-area gap for convex integer lattice tiles

> **Status for citation (2026-12-16).** We prove that convex bodies tiling ℝⁿ by integer translates have surface area asymptotically at least 1.4191… times that of the equal-volume ball, strictly above the √2 that Novaga and Song showed is achievable when the lattice may vary. This answers negatively the fixed-lattice question of Novaga and Song (Question 16 of arXiv:2611.34898v1, Question 15 in v2). The proof is analytic and relies on Novaga–Song's Gaussian perimeter comparison, Costa's entropy-power concavity and the Fradelizi–Madiman–Wang varentropy bound. Lean 4 checks supporting lemmas only. We have fairly high confidence in the result. The sharp constant and the Naor–Regev O(√n) question remain open. This is an unrefereed preprint.
>
> Pinned commit: [`a74b354`](https://github.com/nazeeh111/open-mathematics/tree/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/19-integer-lattice-tiles) · Paper: [paper.pdf](paper.pdf) (blob `0cc03a7`) · [LaTeX source](paper.tex) · [How to cite](#cite)


The answer to the fixed-lattice question of Novaga and Song (Question 16 of arXiv:2611.34898v1, Question 15 in v2) for the standard integer lattice is **no**. Every sequence of convex integer tiles satisfies

$$
\liminf_{n\to\infty}\frac{\mathcal H^{n-1}(\partial K_n)}{\mathcal H^{n-1}(\partial B_n)}
\ge \sqrt{2(1-2\log q)}=1.4191276400\ldots>\sqrt 2,
$$

where $B_n$ is an equal-volume ball, $v=(2\pi e)^{-1}$ and $q=\Pr(|N(0,v/2)|\le 1/2)$. The sharp fixed-lattice constant and the existence of convex integer tiles with surface area $O(\sqrt n)$ remain undetermined here. [Paper (PDF)](paper.pdf) · [Self-contained LaTeX source](paper.tex)

## Where the lattice enters

Folding each integer coset into the centered cube increases a radial Gaussian density. Consequently, even a Gaussian centered at the posterior mean of a uniform point in the tile assigns at most $q^n$ mass to the tile at variance $v/2$. Relative entropy converts this loss into a strict entropy-power bound at noise variance $v$. Costa concavity carries it to smaller noise. Log-concave varentropy concentration then makes it detectable in the original Novaga–Song perimeter comparison, before rearrangement to the ball.

## Status check and attribution

On December 2, 2026, we checked the primary source and searched for the paper identifier, the authors and question number, and the fixed-lattice sharp constant. We repeated the resolution search after deriving the gap. The source explicitly poses this case and proves the sharp upper bound with a varying lattice. The search found no earlier resolution of Question 16 of v1 (Question 15 of v2). The mathematical proof is independent of that search outcome. [Novaga–Song, Proposition 3 and Question 16](https://arxiv.org/html/2611.34898v1) · [Naor–Regev, Question 2](https://arxiv.org/abs/2301.02862)

The paper uses the existing Novaga–Song comparison, Costa concavity and log-concave varentropy theorem. The argument contributed here is the fixed-lattice posterior mass penalty, its propagation along the entropy-power curve and the resulting strict perimeter bound. This repository hosts a preprint.

## Reproduction and verification

From this directory, build the paper with Tectonic and reproduce the displayed constant using standard-library Python.

```sh
SOURCE_DATE_EPOCH=1796169600 tectonic paper.tex
python3 check.py
```

The script checks the posterior entropy and mean-square-error inequalities independently for the unit interval using two midpoint grids for the Gaussian convolution. It also checks 325 rational two-dimensional shears using exact polygon clipping. These finite computations illustrate the coordinate normalization in the [Voronoi pullback obstruction](pullback.md). A separate [ball-overlap calculation](packing.md) records a second route and its limitation. Neither auxiliary argument is needed for Theorem 1.

Lean 4.19.0 checks the Gaussian integral bound over an integer fundamental domain, including arbitrary center and factorization into one-dimensional interval integrals. It also checks the scalar logarithmic inequality, concavity chord, strict factor and small-noise limit. The acceptance file audits transitive axioms. The [exact geometric question](lean/Target.lean) is defined as a proposition. The posterior entropy and Fisher-information estimates, Costa concavity, varentropy concentration and Novaga–Song perimeter comparison are used in the analytic proof. An end-to-end Lean proof of the negation remains open. [Reproduction and formal scope](lean/)

## Cite

```bibtex
@misc{AbdulHadi2026IntegerLatticeTiles,
  author       = {Nazeeh Abdul-Hadi},
  title        = {A strict surface-area gap for convex integer lattice tiles},
  year         = {2026},
  howpublished = {Unrefereed preprint, GitHub repository nazeeh111/open-mathematics, commit a74b35411980e7a84a0ff5a30eed9ea5ec312ae7},
  url          = {https://github.com/nazeeh111/open-mathematics/tree/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/19-integer-lattice-tiles},
  note         = {Software Heritage: swh:1:dir:d3118b61d816a4584335adeb3c7f0e3dcc6ef75b;origin=https://github.com/nazeeh111/open-mathematics;anchor=swh:1:rev:bfb5c3c5485b08bee48c68d0f61a86b1cf41222d;path=/problems/19-integer-lattice-tiles/}
}
```
