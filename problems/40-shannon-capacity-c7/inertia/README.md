# Translation-invariant inertia bounds for powers of the seven-cycle

[Paper](main.pdf) · [LaTeX](main.tex) · [Printed lists](types.tex) · [Source archive](arxiv.tar.gz)

Let $I_d$ be the smallest Cvetković upper bound on $\alpha(C_7^{\boxtimes d})$ among translation-invariant Hermitian weighted adjacency matrices. The weights can depend on the full difference vector. The paper proves

```math
\lim_{d\to\infty} I_d^{1/d}=5.
```

This rules out an improvement over Lovász by this method. The number 5 concerns the asymptotic performance of the restricted bound. The Shannon capacity remains open. Without translation invariance, covering by translates of a clique gives an upper estimate of $7/2$ for the limsup of the optimal inertia roots.

The proof first characterizes the minimum size of the positive set of a positive-mean function in a tensor power. It then gives a degree-ten certificate. The paper prints every index needed to reconstruct it.

## Exact checks

Run in this directory with Python 3.11 or later. The programs use only the standard library.

```sh
python3 -IB certificate.py
python3 -IB certificate.py --solve
python3 -IB audit.py
```

[The first checker](certificate.py) verifies nine identities with 594 positive [coefficients](weights.json) in the real cubic subfield of the seventh cyclotomic field. It checks every ordering using pooling of adjacent blocks. The second command reconstructs the weights from the printed indices by fraction-free elimination.

[The independent checker](audit.py) uses all 59,049 signed character vectors on each of 531 distinct types, totaling 31,355,019 dot products. It computes the character sums using cyclic convolution, proves nonsingularity modulo a prime and tests all 64 consecutive partitions on each of the 8,008 ordered types. Triangles cover 2,016 labeled orderings. The nine lists cover the remaining 3,024, including ties and zeros by continuity.

To check the archive, extract it and run the same commands with `anc/` before each script name. Compile `main.tex` in the extracted directory. The [parent directory](../) gives the reproducible packaging command and the separate lower-bound construction.
