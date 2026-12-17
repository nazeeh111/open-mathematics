# Extremal reward laws and the cost of finite support in the i.i.d. prophet inequality

[Preprint](profiles.pdf) · [LaTeX](profiles.tex) · [Self-contained source package](arxiv.tar.gz) · [Verification and contributions](review.md)

Take $k$ selections from $N$ independent observations of a known nonnegative law with finite positive mean. Write $D=\sqrt{k(N-k)/N}$. As $D$ tends to infinity, Theorem 1.1 characterizes all laws attaining the [worst leading loss](../gaussian-limit/). After normalization, the upper quantiles converge on a window of width $D/N$ around rank $k/N$.

Let $v_{k,N}^{(s)}$ allow at most $s$ distinct values, counting zero if present. The law may change with both budgets. Theorem 1.2 proves

$$
\kappa_s=\lim_{D\to\infty}\frac{k}{D}(1-v_{k,N}^{(s)}),
\qquad \kappa_1=\kappa_2=0,\qquad
\kappa_s<\kappa_{s+1}<\kappa \quad (s\ge2).
$$

Here $\kappa$ is the unrestricted constant. The gap $\kappa-\kappa_s$ is asymptotic to $K/s^2$ with an explicit positive integral for $K$. The same coefficient applies to $k(v_{k,N}^{(s)}-v_{k,N})/D$ if $s\to\infty$ and $s^2\sqrt{(\log D)/D}\to0$.

Theorem 6.1 gives $\kappa_3=0.132447139880686180250663\ldots$. The unique limiting profile has normalized values $1,1/2,0$. Its two upper probabilities are $k/N\pm q_*D/N$ to leading order, where $1.24685867462460<q_*<1.24685867462462$. The [finite tests](verified/three.txt) include an example where the best limiting parameter is suboptimal.

The [unrestricted adjacent-horizon proof](../monotonicity/) is independent of these asymptotics.

## Reproduction

From this directory use Python 3.10 or later with the standard library.

```sh
python3 -I -B anc/three.py
python3 -I -B audit/recheck.py
python3 -I -B audit/package.py /path/to/new-output.tar.gz
```

The two calculations use different Gaussian bounds and different integer recursions. Compare [the primary output](verified/three.txt) and [the second calculation](verified/recheck.txt). The last command regenerates the submission package.

Extract [arxiv.tar.gz](arxiv.tar.gz) in a new directory. It contains the manuscript with its bibliography and the primary certificate. Run

```sh
pdflatex -halt-on-error -no-shell-escape profiles.tex
pdflatex -halt-on-error -no-shell-escape profiles.tex
pdflatex -halt-on-error -no-shell-escape profiles.tex
python3 -I -B anc/three.py
```
