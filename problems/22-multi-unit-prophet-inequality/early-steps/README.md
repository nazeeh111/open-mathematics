# The first three horizon increments in multi-unit i.i.d. prophet inequalities

[Paper](early.pdf) · [LaTeX](early.tex) · [arXiv source package](arxiv.tar.gz) · [Lean 4 theorem](../monotonicity/lean/Prophet58/Early.lean) · [Review](review.md)

For each positive capacity $k$, write $v_{k,n}$ for the infimum of the optimal online expected reward divided by the expected top-$k$ sum over known nonnegative i.i.d. laws with finite positive mean. Theorem 1.1 gives the following bounds.

| Shorter horizon $n$ | Bound for $v_{k,n}-v_{k,n+1}$ | Formal proof |
| --- | --- | --- |
| $k$ | $\ge 3/(512(k+1))$ | [FirstDrop](../monotonicity/lean/Prophet58/FirstDrop.lean) |
| $k+1$ | $> 3/(2800(k+1))$ | [SecondDrop](../monotonicity/lean/Prophet58/SecondDrop.lean) |
| $k+2$ | $> 1/(1500(k+2))$ | [ThirdDrop](../monotonicity/lean/Prophet58/ThirdDrop.lean) |

The first step uses a law on three points. At the next two steps a conditional deletion simulates the longer policy on the shorter sequence. A cubic or a pair of convex polynomials bounds its expected cost. An exponential tilt of a stopped Bernoulli sequence gives a lower bound on the loss of the longer policy relative to the prophet. Both estimates apply at the actual infimum, and the law may change between horizons.

The [general theorem](../monotonicity/) deals with every horizon. The second and third estimates above improve its common bound on those steps. The [earlier finite-capacity](../near-capacity/finite/) and [three-rejection](../near-capacity/three-rejections/) results use other methods, with stronger constants in some ranges.

## Reproduction

Run `python3 -I -B audit/check.py` using the standard library. It verifies the rational comparisons in Sections 3–5, reconstructing the polynomials by convolution. It also compares the stopped recursion and the closed form for both rejection budgets and capacities 1 through 64. The all-capacity proof uses a polynomial identity and the signs of its coefficient sums.

Run `sh ../monotonicity/lean/verify.sh` with the pinned Lean toolchain and Mathlib dependencies. The theorem `Prophet58.IID.early` proves the three bounds together in the product-law model. It has no numerical input table. See the [formal scope and reproduction instructions](../monotonicity/lean/).

The archive contains `early.tex` with its bibliography and `anc/check.py`. Unpack it into a new directory and run

```sh
python3 -I -B anc/check.py
for pass in 1 2 3; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error early.tex || exit 1
done
```

The manuscript builds without network access, a bibliography processor or generated figures. The submission package is provided for review and reuse. No submission or acceptance is implied.
