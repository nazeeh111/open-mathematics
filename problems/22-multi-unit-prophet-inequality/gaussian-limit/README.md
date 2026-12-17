# The sharp large-capacity loss in the i.i.d. prophet inequality

[Preprint](limit.pdf) · [LaTeX](limit.tex) · [Self-contained source package](arxiv.tar.gz) · [Verification and contributions](review.md)

Let $v_{k,N}$ be the infimum of the optimal online expected reward divided by the expected sum of the largest $k$ of $N$ observations. The common law is known, nonnegative and has finite positive mean. Write $D=\sqrt{k(N-k)/N}$. Theorem 1.1 gives

$$
-1.85\sqrt D\le k(1-v_{k,N})-\kappa D\le2.85\sqrt D
\qquad(D\ge4),\qquad 0.15535<\kappa<0.1575.
$$

The constant is the least expected positive part of a Brownian endpoint after subtracting an adapted drift whose law at an independent uniform time is dominated by a standard normal in convex order. Theorem 1.2 proves uniqueness and shows that this pooled law is exactly normal at the optimum. Requiring domination at each time separately raises the optimum above $0.18$.

Corollary 7.1 bounds weighted sums of the normalized adjacent drops with an explicit error. Corollary 7.3 determines the large-capacity limit of the coefficient in the [fixed-capacity expansion](../horizon-expansion/). The [strict comparison for each adjacent pair](../monotonicity/) has a separate proof.

## Reproduce the results

The commands below start in this directory with Python 3.10 or later. The Python programs use only the standard library.

```sh
python3 -I -B anc/lower.py
python3 -I -B anc/upper.py
python3 -I -B audit/witness.py
python3 -I -B audit/alternate.py
python3 -I -B audit/projection.py
python3 -I -B audit/revelation.py
python3 -I -B audit/direct.py
```

The first two scripts verify the numerical bounds in Section 8. The next two check them by different arithmetic. The last three test the policy projection, the observation hypothesis and the direct Lean application. [Recorded outputs](verified/)

The archive contains the full local Lean project for Proposition 2.2 in its binary formulation and Corollary 2.3. It requires Lean 4.19.0 and the dependencies pinned by its Lake manifest. The manuscript builds independently of Lean. In a new directory extract [arxiv.tar.gz](arxiv.tar.gz) and run

```sh
pdflatex -halt-on-error -no-shell-escape limit.tex
pdflatex -halt-on-error -no-shell-escape limit.tex
pdflatex -halt-on-error -no-shell-escape limit.tex
sh anc/verify.sh
```

The verification script reruns the two primary Python programs, builds the Lean project and checks [the direct application](anc/Check.lean). To regenerate the source package from the repository, use `python3 -I -B audit/package.py /path/to/new-output.tar.gz` from this directory. The script checks all 84 Lean project files against [their inventory](audit/lean.sha256).
