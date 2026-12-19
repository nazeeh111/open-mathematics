# Adjacent differences and a second-order expansion for the i.i.d. prophet constants

[Paper](one.pdf) · [LaTeX](one.tex) · [arXiv source and standalone Lean project](arxiv.tar.gz) · [Verification record](review.md) · [Full multi-unit result](../monotonicity/)

With a single choice, let $v_n$ denote the infimum of optimal expected online reward divided by the expected maximum over $n$ draws. Each horizon allows any known nonnegative i.i.d. law with finite, strictly positive mean. Let $\beta=\inf_{n\ge1} v_n$.

**Theorem 1.1.** For every integer $n\ge1$,
$$
 v_n-v_{n+1}>\frac{1}{100n^2},\qquad v_n>\beta+\frac{1}{100n}.
$$

[Lean 4](../monotonicity/lean/Prophet58/MeshComplete.lean) verifies both inequalities in the product-law model. The proof interpolates between the two finite recursions by increasing the first step length and decreasing each remaining length by the same amount. The exact calculation for the nine smallest comparisons uses no external numerical assumptions.

**Theorem 1.2.** The scaled adjacent differences $n^2(v_n-v_{n+1})$ tend to a constant $d$ with $0.243548<d<0.243549$. More precisely,
$$
 v_n=\beta+\frac{d}{n}-\frac{d\log n}{6n^2}+\frac{w}{n^2}+o(n^{-2}).
$$
Writing $a=1/\beta-1$ and $g(y)=a+y-y\log y$, the leading coefficient is $d=\beta^2/(2\int_0^1 g(y)^{-2}\,dy)$. The constant $w$ is given in equation (4.8). The proof isolates the endpoint of the Hill–Kertz recursion and controls the remaining errors by a summable sequence. This theorem is proved in the paper, with rational bounds for the numerical enclosure.

[Dongchen Li](https://arxiv.org/pdf/2612.28096v1#page=50) also obtains the coefficients $d$ and $-d/6$ with an $O(n^{-2})$ remainder. The further constant term here gives the limit of the adjacent differences. The [first version](https://github.com/nazeeh111/open-mathematics/blob/875966b5a5506d667063f3a5f17315fd211e8a36/problems/22-multi-unit-prophet-inequality/one-choice-kernel/one.pdf) and Li's preprint are dated December 14 and December 17, 2026, respectively.

## Reproduce

Use Python 3 in this directory. The first two checks are also in the submission. The separate checks in `audit` use Bernstein coefficients and a different quadrature rule.

```sh
python3 -I -B anc/check.py
python3 -I -B anc/constant.py
python3 -I -B audit/independent.py
python3 -I -B audit/endpoint.py
```

For the standalone proof, unpack [arxiv.tar.gz](arxiv.tar.gz) in an empty directory. It contains the [application](anc/Check.lean), all local Lean sources, the dependency manifest and the scripts. From the extraction root run the following with Lean 4.19.0 and the pinned Mathlib dependencies available.

```sh
sh anc/verify.sh
```

The check regenerates the finite declarations, compares them byte for byte, builds all 92 imported project modules, verifies the direct statement and checks 33 axiom reports. The [full repository proof](../monotonicity/lean/) can be built separately.

From the same extraction root compile the paper with three passes of pdfLaTeX.

```sh
for pass in 1 2 3; do
  pdflatex -halt-on-error -no-shell-escape -interaction=nonstopmode one.tex || exit 1
done
```

No remote data, figures or bibliography processor are needed to compile the manuscript. The [packaging script](audit/package.py) reconstructs the archive from the repository with `python3 -I -B audit/package.py output.tar.gz`. The files are prepared for submission. They do not indicate submission, endorsement or external review.
