# Uniform estimates for adjacent differences

[Preprint](bounds.pdf) · [LaTeX](bounds.tex) · [Submission archive](arxiv.tar.gz) · [Verification](review.md)

For $1\le k\le T$ let $v_{k,T}$ denote the infimum of the ratio of optimal online to prophet expected reward over known nonnegative i.i.d. laws of finite positive mean. Set $N=T+1$, $M=N-k$ and $D=\sqrt{kM/N}$. The **upper** estimate in

$$
\frac{23}{20000}<\frac{MT}{D}(v_{k,T}-v_{k,N})\le 2
$$

is proved in Lean 4 for every choice of the parameters. The lower estimate uses the [general comparison](../monotonicity/) and [sharper loss inequality](../stopped-moment/). Section 5 gives a separate proof that the limsup of the middle expression is at most $1/\sqrt{2\pi}$ as both $k$ and $M$ tend to infinity.

The scale telescopes up to a factor of two. For $D_t=\sqrt{k(t-k)/t}$, $D_\infty=\sqrt k$ and $k\le s<t\le\infty$, the quantity $k(v_{k,s}-v_{k,t})$ lies strictly between $(23/20000)(D_t-D_s)$ and $4(D_t-D_s)$.

## Reproduce the checks

The following arithmetic replays use Python 3 and the standard library. Run them in this directory.

```sh
python3 -I -B anc/verify.py
python3 -I -B audit/ordinary.py
python3 -I -B audit/direct.py
```

The first checks the four test functions, the rational margins and the comparisons of normalized differences. It takes the enclosures for the scaled differences from [Proposition 8.1](../adjacent-differences/differences.pdf#page=20). The second verifies the starting bounds using ordinary four-value laws. The last tests omissions and substitutions in the application. See the [outputs](verified/).

In an empty directory extract the [archive](arxiv.tar.gz). With Lean 4.19.0, Lake and the pinned dependencies, run the standalone application. The paper itself compiles directly with pdfLaTeX.

```sh
sh anc/verify.sh
for pass in 1 2 3
do
    pdflatex -no-shell-escape -halt-on-error bounds.tex
done
```

The archive can be regenerated from this checkout using `python3 -I -B audit/package.py /tmp/bounds.tar.gz`. Its local Lean inputs are pinned by [SHA-256](audit/lean.sha256).
