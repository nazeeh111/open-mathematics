# Signed symmetries of linear codes on the seven-cycle

> **Status for citation (2026-12-16).** Among the linear independent sets in C₇^⊠13 with a signed coordinate symmetry beyond the identity and simultaneous negation, the maximum dimension is seven; any dimension-eight code must have signed stabilizer exactly {I, −I}. This is a narrow structural restriction, not a capacity result. The existence of a dimension-eight linear code, which would give Θ(C₇) ≥ 7^{8/13} > 3.311, remains open, as does the unrestricted capacity. We have high confidence in the finite theorem. There is no Lean formalization. This is an unrefereed preprint.
>
> Pinned commit: [`a6ab401`](https://github.com/nazeeh111/open-mathematics/tree/a6ab401322e073913763bd6a2b3d62a3e61617ad/problems/40-shannon-capacity-c7/symmetry) (branch `research/c7-capacity-advance`, not main) · Paper: [main.pdf](main.pdf) (blob `5503084`) · [LaTeX source](main.tex) · [How to cite](#cite)


[Paper](main.pdf) · [LaTeX](main.tex) · [Source archive and both checkers](arxiv.tar.gz)

Among the linear independent sets in $C_7^{\boxtimes 13}$ with a signed coordinate symmetry beyond identity and simultaneous negation, the maximum dimension is **seven**. Any dimension-eight code must have signed stabilizer exactly $\{I,-I\}$. A dimension-eight example would give $\Theta(C_7)\ge 7^{8/13}>3.311$. The existence of such an example remains open, as does the unrestricted capacity.

Section 2 reduces the problem to two permutations of order three. The Python checker uses signed sums and the three eigenspaces. The C++ checker uses collisions of binary subset sums. The first case has three triples and four fixed coordinates. For the second case both methods exclude all 45,600,000 normalized systems with four triples and one fixed coordinate.

From the problem directory, run the following commands with Python 3.11 or newer and a C++20 compiler.

~~~sh
mkdir -p .work
python3 -IB symmetry/check.py
c++ -std=c++20 -O3 symmetry/audit.cpp -o .work/audit-symmetry
.work/audit-symmetry
~~~

In the extracted archive both programs are under `anc/`. The paper builds with pdfLaTeX. The repository command `python3 -IB package.py symmetry` creates the archive and compiles in a clean directory.

The rank-five question and the parity-check formulation are discussed in the [December reports on linear codes and quotients](https://www.gokhanmergen.com/agentic-information-theory/problems/shannon-capacity-c7.html). The present proof uses the classical Lovász bound for its small-rank estimates. OpenAI Codex developed the argument and the two programs. A fresh-context review independently reproduced the order-three eliminations.

## Cite

```bibtex
@misc{AbdulHadi2026C7SignedSymmetries,
  author       = {Nazeeh Abdul-Hadi},
  title        = {Signed symmetries of linear codes on the seven-cycle},
  year         = {2026},
  howpublished = {Unrefereed preprint, GitHub repository nazeeh111/open-mathematics, branch research/c7-capacity-advance, commit a6ab401322e073913763bd6a2b3d62a3e61617ad},
  url          = {https://github.com/nazeeh111/open-mathematics/tree/a6ab401322e073913763bd6a2b3d62a3e61617ad/problems/40-shannon-capacity-c7/symmetry}
}
```
