# Selecting three rows from six in a real isometry

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [arXiv package](arxiv.tar.gz) · [Lean theorem](lean/GTZ/Theorem.lean) · [Verification](verification.md) · [Cite](#cite)

**For each matrix, one fixed choice of three rows works for every input vector.** If $U$ is a real $6\times3$ matrix with $U^{\mathsf T}U=I_3$, then some three-element set $J$ satisfies

$$
\sum_{i\in J}(Ux)_i^2 \ \ge\ \frac16\sum_{i=1}^6 (Ux)_i^2
\qquad\text{for every }x\in\mathbb R^3.
$$

The sum over all six coordinates equals $\|x\|^2$ because the columns are orthonormal. The smallest fraction kept by $J$, over all nonzero inputs, is the least eigenvalue of $U_J^{\mathsf T}U_J$. Thus the sharp bound is

$$
m(U)=\max_{|J|=3}\lambda_{\min}(U_J^{\mathsf T}U_J)\ge\frac16.
$$

If the six rows span six distinct lines, the best triple keeps **strictly more** than one sixth for every nonzero input. The [Lean 4 theorem](lean/GTZ/Theorem.lean) and its [audit](lean/Audit.lean) cover the bound, strictness and all cases of equality. The kernel checks the full finite certificate.

The [illustrated paper](paper.pdf) shows the sharp example on page 2, the equality patterns on page 5 and the treatment of signs on page 9.

## Why one sixth is best possible

Take the three-dimensional subspace of $\mathbb R^6$ consisting of all vectors

$$
y=(a,b,c,d,d,d),\qquad d=\frac{\sqrt5}{3}(a+b+c).
$$

Choose the columns of $U$ to be any orthonormal basis of this subspace. As $x$ varies, $Ux$ runs through exactly these vectors $y$.

By Cauchy–Schwarz, $(a+b+c)^2\le 3(a^2+b^2+c^2)$. The first three coordinates therefore keep at least one sixth of the squared length, since

$$
\|y\|^2=a^2+b^2+c^2+\frac53(a+b+c)^2\le 6(a^2+b^2+c^2).
$$

Equality holds at $a=b=c=1$. Could another triple do better?

* A triple containing just one copy of $d$ can be written as $(a,b,d)$ after relabeling. Set $(a,b,c)=(1,1,-5)$. The three chosen squares add to $7$ and all six add to $42$.
* A triple containing at least two copies of $d$ misses at least two of $a,b,c$. Give two missed coordinates the values $1,-1$ and the other coordinate the value $0$. Then $d=0$, and all three selected coordinates vanish.

This accounts for all twenty triples. The set $\{1,2,3\}$ achieves the best possible guarantee, exactly $1/6$.

## When does equality hold?

The example above is case $A$ of [Theorem 1.1](paper.pdf). There are exactly four cases if we allow reordering the rows, changing their signs and multiplying on the right by an orthogonal matrix. These operations preserve the two counts below, which distinguish the cases.

| Case | Distinct lines through the rows | Nonsingular triples |
| --- | ---: | ---: |
| $A$ | 4 | 10 |
| $B$ | 5 | 12 |
| $B^{\mathsf T}$ | 4 | 12 |
| $C$ | 5 | 13 |

In each case every nonsingular triple has least Gram eigenvalue exactly $1/6$. Lean checks the [four representatives](lean/GTZ/Four.lean) and distinguishes them by a separate calculation using [squared row lengths](lean/README.md#distinguishing-the-four-classes).

## How the proof covers every frame

Suppose even the best triple keeps at most one sixth in its worst direction. The proof shows that this forces one of the four equality cases above. That also rules out every strict counterexample.

1. **Choose coordinates.** Move a triple of largest absolute determinant to the top. It is invertible because $U$ has rank three. Change the column basis so that these three rows form the identity. Each of the twenty new determinants is an old determinant divided, up to sign, by the largest one. All lie in $[-1,1]$.
2. **Narrow the possibilities.** Lemma 2.1 gives two alternatives for the squared determinants of each triple, including singular triples. The proof keeps both alternatives. The [interval calculation](cover.cpp) splits the whole bounded region into closed pieces. Each piece is either impossible or lies near one of the listed patterns. Keeping both sides of every cut preserves equality. Lean proves the same coverage with [18,383 integer identities](certificate/).
3. **Turn proximity into equality.** In a surviving region let $t$ be the largest absolute determinant among the positions that should be zero. The region gives $t\le 1/400$. [Rational estimates](lean/GTZ/Weights.lean) and [cofactor identities](lean/GTZ/Local.lean) give $t\le 300t^2$. If $t>0$, division gives $1\le 300t\le 3/4$, a contradiction. Hence $t=0$. Proposition 3.2 then recovers the exact magnitudes and signs up to the allowed symmetries.

All four patterns have repeated row directions. That is why six distinct lines force strict inequality.

## Check the theorem

From this directory, with Lean 4.19.0 and the pinned mathlib dependencies, run

```sh
cd lean
lake exe cache get
lake build GTZ.Theorem
lake env lean -DwarningAsError=true Audit.lean
```

The complete proof data are checked in. For the [Python audit](certificate/audit.py), regeneration comparison and regression tests as well, run [`./verify.sh`](verify.sh) from the problem directory. [Setup and proof map](lean/)

## Scope and credit

This computer-assisted preprint resolves the real $(n,k)=(6,3)$ case. The general real conjecture, other dimensions and complex frames are outside the claim. It has not undergone human peer review.

The [verification record](verification.md) separates the interval computations from the Lean results. [Original question and sources](../../RESEARCH_PLAN.md#m31).

The question comes from [Goreinov, Tyrtyshnikov and Zamarashkin, equation (2.6)](https://doi.org/10.1016/S0024-3795%2896%2900301-1). [Sengupta and Pautov](https://arxiv.org/abs/2604.05944v5) proved the two-column case. [Sun](https://arxiv.org/abs/2611.34506v1) gave a constructive weighted proof. [Holden, Theorem 7.2](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/references/holden-ra18-2026-09-13/manuscript) covers at most five real row directions here and separately treats complex counterexamples. [Nesterenko](https://arxiv.org/abs/2511.02387v2) gave extremal examples using weighted series-parallel graphs.

[Acevedo, Blekherman, Debus, Lee and Riener, Theorem 3.30](https://arxiv.org/abs/2612.26932v1) independently proved the sharp six-row bound. Their [six-row certificates](https://github.com/TheNitromeFan/locally-psd-gtz/tree/1c2d58b854b8131e30ef0b352bb5326d8f626ec9/gtz/6-3) rule out strict counterexamples. The proof here also determines every equality frame. [Comparison and replay](verification.md#independent-proof-of-the-bound)

## Cite

The [16 December revision](https://github.com/nazeeh111/open-mathematics/blob/86b2bb37b892a42e87a9be19ee32baf1784a5a9c/problems/31-real-gtz/paper.pdf) documents the formal proof. The [27 December revision](https://github.com/nazeeh111/open-mathematics/blob/471dc42ce81f41166e21824481354800a813e526/problems/31-real-gtz/paper.pdf) cites the independent proof. The 28 December revision adds a worked example and three diagrams. The [first version](https://github.com/nazeeh111/open-mathematics/tree/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/31-real-gtz/) and its archival identifier remain available.

```bibtex
@misc{AbdulHadi2026RealGtzRevised,
  author       = {Nazeeh Abdul-Hadi},
  title        = {Selecting three rows from six in a real isometry},
  year         = {2026},
  note         = {Preprint, revised December 28, 2026},
  url          = {https://github.com/nazeeh111/open-mathematics/blob/4ad8ee2c4cb8b8e62b3b8cc4f42a1c0c8be0573f/problems/31-real-gtz/paper.pdf}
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
