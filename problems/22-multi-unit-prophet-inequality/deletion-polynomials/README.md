# The cost of deleting one observation in multi-unit i.i.d. prophet inequalities

[Preprint](coins.pdf) · [LaTeX](coins.tex) · [Source archive](arxiv.tar.gz) · [Verification and contributions](review.md)

When a calibrated policy is shortened by one draw, a deletion can still be pending on entry to the forced suffix. Let $M$ be the rejection budget. This paper determines the sharp leading term and the next correction for the supremum $Z_M$ of the corresponding cost over arbitrary finite selection budgets and history-dependent probabilities. For $M\ge2$,

$$
Z_M < \sqrt{\frac{7M}{108\pi}}\left(1-\frac{\xi_M}{M}\right),
\qquad \xi_M=\max\{0.3,0.69-0.073\sqrt M\}.
$$

The expansion in Theorem 1.1 has relative correction $-d/M$, with $0.55397454<d<0.55397455$. The exact representation uses the mean absolute deviation of a limiting count. The finite recurrence turns out to have only real zeros. A separate estimate for sums of independent Bernoulli variables converts variance bounds into cost bounds. A stronger proposed correction of $3/5$ fails at $M=7$.

For $N=k+M$ put $D=\sqrt{kM/N}$ and $G=M(N-1)(v_{k,N-1}-v_{k,N})/D$. In the [original i.i.d. problem](../), each horizon has its own infimum over known nonnegative laws of finite positive mean. Theorem 1.2 yields $G>0.00030$ for $k\ge8M$, $G>0.00124$ for $k\ge9M$ and $G>0.002$ for $k\ge10M$. For $M\ge4$ these comparisons require no charges on individual selection probabilities. See the [general sign result](../monotonicity/) and [uniform coefficient](../stopped-moment/) for the entire range.

The [Lean application](anc/Check.lean) concerns Theorem 8.1. For $M\ge13$ it gives a finite polynomial bound on the cost. For $k\ge8M$ and either $M\ge57$ or $k\ge8M+640$ in that range it proves $G>1/4000$ in the original model, including independent private randomness. The sharp expansion is analytical.

## Reproduce

Run these commands in the repository copy with Python 3 and its standard library.

```sh
python3 -I -B anc/bounds.py
python3 -I -B audit/independent.py
python3 -I -B audit/direct.py
```

The first two scripts verify the small budgets and the expansion constants by different computations. The last tests the integrity checks on the Lean application. Compare with the [recorded outputs](verified/).

Extract the source archive into an empty directory. With pdfLaTeX and Lean 4.19.0, Lake and the pinned Mathlib dependencies available, run

```sh
for pass in 1 2 3
do
    pdflatex -no-shell-escape -halt-on-error coins.tex
done
sh anc/verify.sh
```

The archive includes all 159 imported local proof modules. To regenerate it from the repository, run `python3 -I -B audit/package.py /tmp/coins.tar.gz` here. The builder checks a [SHA-256 inventory](audit/lean.sha256) before packaging.
