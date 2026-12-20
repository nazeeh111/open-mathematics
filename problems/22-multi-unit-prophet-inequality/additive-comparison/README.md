# Additive and multiplicative losses in multi-unit i.i.d. prophet inequalities

[Preprint](additive.pdf) · [LaTeX](additive.tex) · [Source archive](arxiv.tar.gz) · [Verification and contributions](review.md)

Let $V$ be the optimal online reward for at most $k$ selections and let $P$ be the expected sum of the largest $k$ of $n$ observations. The common law is known. Write $v$ for the infimum of $V/P$ over nonnegative laws with finite positive mean, $C=k(1-v)$ and $A$ for the supremum of $P-V$ over laws on $[0,1]$.

The finite theorem identifies $A(s)=\sup(sP-V)$ on the unit interval, $0\le s\le1$, as the minimum expected excess of a count above $k$. The rule chooses a cutoff before each independent uniform rank and keeps counting hits after exhaustion. The cutoffs pooled over time have law $s\,\mathrm{Beta}(k,n-k)+(1-s)\delta_0$. Requiring only domination by this law in convex order gives the same value. In particular $A(s)=0$ exactly for $s\le v$. The optimizers on the two sides may differ.

Set $m=n-k$ and $D=\sqrt{km/n}$. The paper proves $0\le C-A=O(m/n)$ and gives a constant $\omega>0$ in terms of the [Brownian optimum](../gaussian-limit/). As $D\to\infty$,

$$
\frac{n}{m}(C-A)\longrightarrow\omega,\qquad
A_{k,n}-A_{k,n-1}\sim\frac{\kappa kD}{2mn}.
$$

The two budgets may grow at arbitrary relative rates. The symmetry $A_{k,n}=A_{m,n}$ then gives $C_{k,n}-C_{m,n}=(1-2k/n)\omega+o(1)$. The additive Poisson constants increase strictly at every capacity and have successive differences asymptotic to $\kappa/(2\sqrt k)$.

The [direct Lean application](anc/Check.lean) proves the attained minimum under convex order in the binary history model and its relation to the original ratio infimum, including the independent-seed version. The limiting results have mathematical proofs. The [all-horizon ratio comparison](../monotonicity/) is separate.

## Reproduce

With Python 3 and its standard library, run the following commands here.

```sh
python3 -I -B anc/check.py
python3 -I -B audit/independent.py
python3 -I -B audit/direct.py
```

The first two compare both separately optimized quantities with two selections at three, four and five draws. They use different policy checks and payoff calculations. The third tests the detection of missing and changed direct applications. The [outputs](verified/) include the individual Lean reports.

The source archive includes 87 local Lean modules and the pinned configuration. Extract into an empty directory and use pdfLaTeX and Lean 4.19.0 with Lake and the pinned dependencies.

```sh
for pass in 1 2 3
do
    pdflatex -no-shell-escape -halt-on-error additive.tex
done
sh anc/verify.sh
```

Run `python3 -I -B audit/package.py /tmp/additive.tar.gz` in the repository copy to rebuild the source archive. The script verifies the [Lean inventory](audit/lean.sha256).
