# Selecting three rows from six in a real isometry

[Revised preprint](paper.pdf) · [LaTeX](paper.tex) · [arXiv package](arxiv.tar.gz) · [Reproduction](verification.md) · [Lean project](lean/) · [Cite](#cite)

**Yes.** For every real $6\times 3$ matrix $U$ with orthonormal columns,

$$
\max_{|J|=3}\lambda_{\min}(U_J^{\mathsf T}U_J)\ge\frac16.
$$

The constant is sharp. Up to signed row permutations and orthogonal changes of column basis there are four equality classes. Each has repeated row directions. If all six rows have distinct nonzero directions, one triple gives a positive definite $6U_J^{\mathsf T}U_J-I_3$.

**Verification status.** The paper gives a computer-assisted proof. Lean checks the reduction to the finite cover, the four examples and their inequivalence, and the exact connection to the least eigenvalue. The [new certificate checker](lean/GTZ/Checker.lean) proves how to establish the cover with integer linear combinations. A full kernel replay of the covering computation is still outstanding. The example in [CertificateControls](lean/CertificateControls.lean) covers just one subinterval.

## Why the search is finite

A maximum-volume triple writes the subspace as the graph of a real $3\times 3$ matrix $X$. All entries, signed cofactors and the determinant of $X$ lie in $[-1,1]$. In the twenty squared minors, a candidate for equality or worse has to satisfy one of two sets of linear inequalities at every triple. Both alternatives matter even on exact equality frames.

The [integer interval program](cover.cpp) covers the continuum by closed boxes. It rules out 2,453,211 boxes and leaves 976 in three types of regions. At each type, [rational multipliers](local.py) bound the changes of the large squared minors by $11t^2$, where $t$ is the largest small minor in absolute value. Signed real cofactor identities then give $t\le 300t^2$ with $0\le t\le 1/400$, forcing $t=0$. The paper identifies the remaining matrices explicitly.

## Scope and credit

This computer-assisted preprint resolves the real $(n,k)=(6,3)$ case. The general real conjecture, other dimensions and complex frames are outside the claim. It has not undergone human peer review.

The [verification record](verification.md) separates the interval computations from the Lean results. [Original question and sources](../../RESEARCH_PLAN.md#m31).

The question comes from [Goreinov, Tyrtyshnikov and Zamarashkin, equation (2.6)](https://doi.org/10.1016/S0024-3795%2896%2900301-1). [Sengupta and Pautov](https://arxiv.org/abs/2604.05944v5) proved the two-column case. [Sun](https://arxiv.org/abs/2611.34506v1) gave a constructive weighted proof. [Holden, Theorem 7.2](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/references/holden-ra18-2026-09-13/manuscript) covers at most five real row directions here and separately treats complex counterexamples. [Nesterenko](https://arxiv.org/abs/2511.02387v2) gave extremal examples using weighted series-parallel graphs. The new assertions concern the unrestricted real bound and the exhaustive equality list.

## Cite

The 16 December revision expands the classification argument and describes the certificate checker. The [first version](https://github.com/nazeeh111/open-mathematics/tree/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/31-real-gtz/) remains available. The original citation and archival identifier appear below.

```bibtex
@misc{AbdulHadi2026RealGtzRevised,
  author       = {Nazeeh Abdul-Hadi},
  title        = {Selecting three rows from six in a real isometry},
  year         = {2026},
  note         = {Unrefereed preprint, revised December 16, 2026},
  url          = {https://github.com/nazeeh111/open-mathematics/blob/433b23b764bd323612609bd30227959b58377e96/problems/31-real-gtz/paper.pdf}
}
```

<details>
<summary>Original citation and Software Heritage record</summary>

```bibtex
@misc{AbdulHadi2026RealGtz,
  author       = {Nazeeh Abdul-Hadi},
  title        = {Selecting three rows from six in a real isometry},
  year         = {2026},
  howpublished = {Unrefereed preprint, GitHub repository nazeeh111/open-mathematics, commit a74b35411980e7a84a0ff5a30eed9ea5ec312ae7},
  url          = {https://github.com/nazeeh111/open-mathematics/tree/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/31-real-gtz},
  note         = {Software Heritage: swh:1:dir:1ad22a2c7f4af8dbacbd3f929dff321aed9d6e13;origin=https://github.com/nazeeh111/open-mathematics;anchor=swh:1:rev:bfb5c3c5485b08bee48c68d0f61a86b1cf41222d;path=/problems/31-real-gtz/}
}
```

</details>
