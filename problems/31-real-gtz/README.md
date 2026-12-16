# Selecting three rows from six in a real isometry

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [arXiv package](arxiv.tar.gz) · [Lean theorem](lean/GTZ/Theorem.lean) · [Verification](verification.md) · [Cite](#cite)

Every real $6\times3$ matrix $U$ with $U^{\mathsf T}U=I_3$ has three rows whose smallest singular value is at least $1/\sqrt6$. The constant is sharp. In squared form,

$$
m(U)=\max_{|J|=3}\lambda_{\min}(U_J^{\mathsf T}U_J)\ge\frac16.
$$

The mathematical reduction is Lean-checked conditional on one finite computation, 0 < GTZ.Grid.check 121, which is evaluated by compiled code and reproduced by the repository's C++ verifier. The preprint classifies the four equality classes. The [audit](lean/Audit.lean) checks the conditional theorem with the original row indices.

## When does equality hold?

Up to signed row permutations and a right orthogonal change of basis, the only possibilities are the four [isometries](lean/GTZ/Four.lean) associated to the charts in Theorem 1.1. Every nonsingular triple in each of these frames is sharp. Let $d_i$ be the squared norm of row $i$. The [invariant](lean/GTZ/Classes.lean) in the last column distinguishes the classes.

| Chart | Nonsingular triples | $\sum_i d_i^3$ |
| --- | ---: | ---: |
| $A$ | 10 | $43/36$ |
| $B$ | 12 | $929/972$ |
| $B^{\mathsf T}$ | 12 | $961/972$ |
| $C$ | 13 | $183/196$ |

## Check the theorem

From this directory, with Lean 4.19.0 and the pinned mathlib dependencies, run

```sh
cd lean
lake exe cache get
lake build GTZ.Theorem
lake env lean -DwarningAsError=true Audit.lean
```

The complete proof data are checked in. For the [Python audit](certificate/audit.py), regeneration comparison and regression tests as well, run [`./verify.sh`](verify.sh) from the problem directory. [Setup and proof map](lean/)

## Why the search is finite

A triple of maximum absolute determinant writes the subspace as the graph of a $3\times3$ matrix. Its entries, cofactors and determinant lie in $[-1,1]$. A frame with $m(U)\le1/6$ must pass one of two linear tests at each of its twenty squared maximal minors.

The paper checks a cover by [integer intervals](cover.cpp). The formal proof establishes the same covering statement using [18,383 integer identities](certificate/). Both methods leave only small neighborhoods of the equality supports. [Rational bounds](lean/GTZ/Weights.lean) and [signed minor identities](lean/GTZ/Local.lean) then force every small minor to vanish exactly.

## Scope and credit

This computer-assisted preprint resolves the real $(n,k)=(6,3)$ case. The general real conjecture, other dimensions and complex frames are outside the claim. It has not undergone human peer review.

The [verification record](verification.md) separates the interval computations from the Lean results. [Original question and sources](../../RESEARCH_PLAN.md#m31).

The question comes from [Goreinov, Tyrtyshnikov and Zamarashkin, equation (2.6)](https://doi.org/10.1016/S0024-3795%2896%2900301-1). [Sengupta and Pautov](https://arxiv.org/abs/2604.05944v5) proved the two-column case. [Sun](https://arxiv.org/abs/2611.34506v1) gave a constructive weighted proof. [Holden, Theorem 7.2](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/references/holden-ra18-2026-09-13/manuscript) covers at most five real row directions here and separately treats complex counterexamples. [Nesterenko](https://arxiv.org/abs/2511.02387v2) gave extremal examples using weighted series-parallel graphs. The new assertions concern only the real (6,3) bound and its four equality classes. Rank 3 in general, the weighted (6,3) case, other dimensions and the general conjecture remain open.

## Cite

The 16 December revision includes the formal proof and its certificate. The [first version](https://github.com/nazeeh111/open-mathematics/tree/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/31-real-gtz/) remains available. The original citation and archival identifier appear below.

```bibtex
@misc{AbdulHadi2026RealGtzRevised,
  author       = {Nazeeh Abdul-Hadi},
  title        = {Selecting three rows from six in a real isometry},
  year         = {2026},
  note         = {Unrefereed preprint, revised December 16, 2026},
  url          = {https://github.com/nazeeh111/open-mathematics/blob/86b2bb37b892a42e87a9be19ee32baf1784a5a9c/problems/31-real-gtz/paper.pdf}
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
