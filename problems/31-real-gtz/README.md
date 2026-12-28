# Selecting three rows from six in a real isometry

[Try the twenty choices](https://nazeeh111.github.io/research/real-gtz/) · [Preprint](paper.pdf) · [LaTeX](paper.tex) · [arXiv package](arxiv.tar.gz) · [Lean theorem](lean/GTZ/Theorem.lean) · [Verification](verification.md) · [Cite](#cite)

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

The [illustrated paper](paper.pdf) shows a sharp example on page 2, all twenty triples on page 4, the equality patterns on page 6 and the treatment of signs on page 12. The main argument ends on page 10. Appendices A and B give the interval proof and the separate Lean verification.

## Why one sixth is best possible

Imagine the possible lists of six readings have the form

$$
y=(a,b,c,d,d,d),\qquad d=\frac{\sqrt5}{3}(a+b+c).
$$

These lists form a three-dimensional subspace. Take the columns of $U$ to be any orthonormal basis of it. As $x$ varies, $Ux$ runs through the whole subspace.

[Try rows 1, 2 and 4](https://nazeeh111.github.io/research/real-gtz/). At $(a,b,c)=(1,1,1)$ these rows keep $7/18$ of the sum of squares. Change just $c$ to $-5$ and they keep $7/42=1/6$. We have to use the worst input for each choice.

Write $K$ for the sum of the three selected squares and $L$ for the sum of all six. We want $6K-L\ge0$. Repetition of $d$ reduces the twenty choices to three cases.

| Copies of $d$ kept | Number of choices | Smallest fraction kept |
| --- | ---: | ---: |
| None | 1 | $1/6$ |
| One | 9 | $1/6$ |
| Two or three | 10 | $0$ |

**Keep the first three readings.** Then

$$
6K-L=\frac53\big((a-b)^2+(b-c)^2+(c-a)^2\big).
$$

All three differences vanish at $(1,1,1)$.

**Keep one copy of $d$.** Relabel the other two readings you keep as $a,b$. Then

$$
6K-L=\frac52(a-b)^2+\frac16(5a+5b+2c)^2.
$$

Both squares vanish at $(1,1,-5)$. Since squares are nonnegative, these two identities prove the lower bounds for every real input.

**Keep at least two copies of $d$.** Two of $a,b,c$ are missing. Set those two to $1,-1$ and the remaining one to $0$. Then $d=0$, so you keep none of the squared length.

Ten choices therefore tie for best. No choice guarantees more than one sixth.

## When does equality hold?

The example above is case $A$ of [Theorem 1.2](paper.pdf). There are exactly four cases if we allow reordering the rows, changing their signs and multiplying on the right by an orthogonal matrix. These operations preserve the two counts below, which distinguish the cases.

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
3. **Force exact equality.** Let $t$ be the largest absolute determinant in a position that should be zero. The box gives $t\le 1/400$. Counting how the triples overlap and using cofactor identities gives $t\le 280t^2$. If $t>0$, this forces $1\le 280t\le 7/10$. So every one of those determinants vanishes. Proposition 3.2 recovers the remaining magnitudes and signs.

All four patterns have repeated row directions. That is why six distinct lines force strict inequality.

### What can be checked by hand?

Take rows $123$ as the starting triple. There are nine ways to exchange one row, nine ways to exchange two and one way to exchange all three. Two different triples that are not complements have exactly **four** common neighbors. For example, $123$ and $124$ are both one swap away from $125,126,134,234$.

This count gives a single estimate for the three equality patterns. The [new Lean proof](lean/Exchange.lean) checks the argument in Section 3. The [original formal proof](lean/GTZ.lean) uses 64 one-sided rational estimates for the same step. The **global** part remains computer-assisted. Page 10 works through one exclusion by hand. Appendix A specifies the whole calculation.

## Check the theorem

From this directory, with Lean 4.19.0 and the pinned mathlib dependencies, run

```sh
cd lean
lake exe cache get
lake build GTZ.Theorem
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Exchange.lean
```

The complete proof data are checked in. For the [Python audit](certificate/audit.py), regeneration comparison and regression tests as well, run [`./verify.sh`](verify.sh) from the problem directory. [Setup and proof map](lean/)

## Scope and credit

This computer-assisted preprint resolves the real $(n,k)=(6,3)$ case. The general real conjecture, other dimensions and complex frames are outside the claim. It has not undergone human peer review.

The [verification record](verification.md) separates the interval computations from the Lean results. [Original question and sources](../../RESEARCH_PLAN.md#m31).

The question comes from [Goreinov, Tyrtyshnikov and Zamarashkin, equation (2.6)](https://doi.org/10.1016/S0024-3795%2896%2900301-1). [Sengupta and Pautov](https://arxiv.org/abs/2604.05944v5) proved the two-column case. [Sun](https://arxiv.org/abs/2611.34506v1) gave a constructive weighted proof. [Holden, Theorem 7.2](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/references/holden-ra18-2026-09-13/manuscript) covers at most five real row directions here and separately treats complex counterexamples. [Nesterenko](https://arxiv.org/abs/2511.02387v2) gave extremal examples using weighted series-parallel graphs.

[Acevedo, Blekherman, Debus, Lee and Riener, Theorem 3.30](https://arxiv.org/abs/2612.26932v1) independently proved the sharp six-row bound. Their [six-row certificates](https://github.com/TheNitromeFan/locally-psd-gtz/tree/1c2d58b854b8131e30ef0b352bb5326d8f626ec9/gtz/6-3) rule out strict counterexamples. The proof here also determines every equality frame. [Comparison and replay](verification.md#independent-proof-of-the-bound)

## Cite

The [16 December revision](https://github.com/nazeeh111/open-mathematics/blob/86b2bb37b892a42e87a9be19ee32baf1784a5a9c/problems/31-real-gtz/paper.pdf) documents the formal proof. The [27 December revision](https://github.com/nazeeh111/open-mathematics/blob/471dc42ce81f41166e21824481354800a813e526/problems/31-real-gtz/paper.pdf) cites the independent proof. The [first illustrated version](https://github.com/nazeeh111/open-mathematics/blob/67eb8a99ab054e77f6246178de6a7f0b0c1516f2/problems/31-real-gtz/paper.pdf) introduced the worked example. The [counting proof](https://github.com/nazeeh111/open-mathematics/blob/7487b702d604a18c8d3ddf0976cd6e0a5c1e2c52/problems/31-real-gtz/paper.pdf) added the twenty-triple diagram and two sums of squares. The current edition collects the verification details in two appendices. The [first version](https://github.com/nazeeh111/open-mathematics/tree/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/31-real-gtz/) and its archival identifier remain available.

```bibtex
@misc{AbdulHadi2026RealGtzRevised,
  author       = {Nazeeh Abdul-Hadi},
  title        = {Selecting three rows from six in a real isometry},
  year         = {2026},
  note         = {Preprint, revised December 28, 2026},
  url          = {https://github.com/nazeeh111/open-mathematics/blob/c244e610300df65e974e4b0b586309762ca48390/problems/31-real-gtz/paper.pdf}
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
