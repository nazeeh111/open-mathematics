# Cutoff constraints and the cost of shortening an i.i.d. prophet policy

[Preprint](gate.pdf) · [LaTeX](gate.tex) · [Source archive](arxiv.tar.gz) · [Review and scope](review.md)

For $k$ selections and $M$ rejections, the [adjacent comparison](../monotonicity/) has a positive term $C=k(1-v_{k,k+M})$ and a cost $Z$ for deleting one observation. The cutoff-only problem keeps both budgets and the exact upper cutoff on the probability of selection.

* **Fixed $k$.** Theorem 1.1 bounds the cost in this relaxation by $k^{k+1}e^{-k}/k!$ and proves that the limit as $M$ grows is exactly this number. At $k=2$, $M=2^{512}$, the relaxed cost exceeds $0.504$ and $C\le0.496$. This is an obstruction to the sufficient estimate. The [two-choice infima](../two-choice-kernel/) decrease strictly at this pair.
* **Both budgets growing.** With $D^2=kM/(k+M)$, the sharp limit for the relaxed cost divided by $D$ depends on $(\log M)/k$. Theorem 1.2 identifies the limit. One quadratic condition from the pooled labels gives the sharp coefficient $\sqrt{7/(108\pi)}$ at every growth rate.
* **Calibrated comparison.** Theorem 7.1 gives a joint Brownian limit for the payoff and the two unused budgets. It puts the leading coefficient of $Z$ strictly between $0.096$ and $\sqrt{7/(108\pi)}$ and identifies it as an expectation involving the [Brownian optimizer](../gaussian-limit/).

## Reproduction

Run from this directory with Python 3 and its standard library.

```sh
python3 -I -B anc/check.py
python3 -I -B anc/alternate.py
python3 -I -B audit/direct.py
python3 -I -B audit/sources.py
```

The [outputs](verified/) record independent calculations for the two-choice example and the transition bounds. The latter two commands test the integrity checks used by the standalone Lean application.

Extract the archive into an empty directory. With pdfLaTeX, Lean 4.19.0, Lake and the pinned Mathlib dependencies available, run

```sh
for pass in 1 2 3
do
    pdflatex -no-shell-escape -halt-on-error gate.tex
done
sh anc/verify.sh
```

The [formal application](anc/Check.lean) treats the finite Poisson bound, including the supremum and the original marked trees. The archive includes the 29 local modules required by this proof. To regenerate the archive from the repository run `python3 -I -B audit/package.py /tmp/gate.tar.gz` here.
