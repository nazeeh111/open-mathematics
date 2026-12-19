# The sharp one-step asymptotic for multi-unit i.i.d. prophet ratios

[Preprint](point.pdf) · [LaTeX](point.tex) · [Source archive](arxiv.tar.gz) · [Verification and contributions](review.md)

Choose at most $k$ offers from $N$ i.i.d. observations with known nonnegative law of finite positive mean. Each of $v_{k,N-1}$ and $v_{k,N}$ is the infimum of the optimal online reward divided by the expected sum of the $k$ largest draws at the indicated horizon. As both $k$ and $N-k$ tend to infinity,

$$
v_{k,N-1}-v_{k,N}\sim
\frac{\kappa}{2(N-1)}\sqrt{\frac{k}{N(N-k)}} .
$$

This holds for every relative rate of growth. The [Brownian loss constant](../gaussian-limit/) satisfies $0.15535<\kappa<0.1575$. The [earlier expansion](../gaussian-limit/limit.pdf) gives an average of normalized differences over sufficiently long intervals. It allows a remainder larger than a single step. The new proof uses both calibrated policies, compares quantile spacings and averages over crossing times of the marginal prices.

For fixed budgets see the [two-choice adjacent limit](../adjacent-differences/) and [all-capacity comparison](../monotonicity/). The asymptotic result gives no quantitative rate. The [Lean application](anc/Check.lean) verifies the finite interpolation formulas and energy inequality. The limiting result relies on mathematical analysis outside Lean.

## Reproduce

With Python 3 and its standard library, run the following commands here.

```sh
python3 -I -B anc/check.py
python3 -I -B anc/laws.py
python3 -I -B audit/direct.py
```

The first checks the four-draw optimizer, the obstruction for all evenly spaced rescalings, a successful uneven interpolation and the same-function test. The second independently bounds the two infima using ordinary laws and uniform coverage guarantees. The last tests the pins on the Lean application. The [output directory](verified/) includes the individual axiom reports.

The [archive](arxiv.tar.gz) includes the 80 imported local proof modules and pinned project configuration. In an empty directory extract the archive and run the following commands with pdfLaTeX, Lean 4.19.0, Lake and the pinned dependencies available.

```sh
for pass in 1 2 3
do
    pdflatex -no-shell-escape -halt-on-error point.tex
done
sh anc/verify.sh
```

Run `python3 -I -B audit/package.py /tmp/point.tar.gz` in this checkout to regenerate the archive. The builder checks the [inventory](audit/lean.sha256) of the local import closure.
