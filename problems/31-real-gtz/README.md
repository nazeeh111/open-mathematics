# Selecting three rows from six in a real isometry

**Yes.** For every real $6\times 3$ matrix $U$ with orthonormal columns,

$$
\max_{|J|=3}\lambda_{\min}(U_J^{\mathsf T}U_J)\ge\frac16.
$$

The constant is sharp. Up to signed row permutations and orthogonal changes of column basis there are four equality classes. Each has repeated row directions. If all six rows have distinct nonzero directions, one triple gives a positive definite $6U_J^{\mathsf T}U_J-I_3$.

[Paper](paper.pdf) · [LaTeX](paper.tex) · [arXiv source archive with proof programs](arxiv.tar.gz) · [Verification and formal coverage](verification.md) · [Original question](../../RESEARCH_PLAN.md#m31)

## Why the search is finite

A maximum-volume triple writes the subspace as the graph of a real $3\times 3$ matrix $X$. All entries, signed cofactors and the determinant of $X$ lie in $[-1,1]$. In the twenty squared minors, a candidate for equality or worse has to satisfy one of two sets of linear inequalities at every triple. Both alternatives matter even on exact equality frames.

The [integer interval program](cover.cpp) covers the continuum by closed boxes. It rules out 2,453,211 boxes and leaves 976 in three types of regions. At each type, [rational multipliers](local.py) bound the changes of the large squared minors by $11t^2$, where $t$ is the largest small minor in absolute value. Signed real cofactor identities then give $t\le 300t^2$ with $0\le t\le 1/400$, forcing $t=0$. The paper identifies the remaining matrices explicitly.

## Scope and credit

This computer-assisted preprint resolves the real $(n,k)=(6,3)$ case. The general real conjecture, other dimensions and complex frames are outside the claim. It has not undergone human peer review.

Nazeeh Abdul-Hadi selected the problem and directed the investigation and verification requirements. OpenAI Codex developed the proof, wrote the programs, Lean modules and manuscript, and ran the checks. Separate fresh-context Codex reviewers checked the mathematical argument and interval implementation. The [verification record](verification.md) distinguishes the checks from a complete formal proof.

The question comes from [Goreinov, Tyrtyshnikov and Zamarashkin, equation (2.6)](https://doi.org/10.1016/S0024-3795%2896%2900301-1). [Sengupta and Pautov](https://arxiv.org/abs/2604.05944v5) proved the two-column case. [Sun](https://arxiv.org/abs/2611.34506v1) gave a constructive weighted proof. [Holden, Theorem 7.2](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/references/holden-ra18-2026-09-13/manuscript) covers at most five real row directions here and separately treats complex counterexamples. [Nesterenko](https://arxiv.org/abs/2511.02387v2) gave extremal examples using weighted series-parallel graphs. The new assertions concern the unrestricted real bound and the exhaustive equality list.
