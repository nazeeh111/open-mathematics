# An exact threshold dual for multi-unit i.i.d. prophet inequalities

[Paper](duality.pdf) · [LaTeX](duality.tex) · [arXiv source package](arxiv.tar.gz) · [Verification record](review.md)

For $1\le k<n$ the finite threshold-density program of [Brustle, Perez-Salazar and Verdugo](https://arxiv.org/pdf/2406.17767v2#page=11) attains the sharp worst-case i.i.d. ratio $v_{k,n}$. The optimum satisfies equality in the flow and coverage constraints. The additional multiplier for monotonicity of the quantile can be zero. This settles the finite duality issue discussed in their [Section 6](https://arxiv.org/pdf/2406.17767v2#page=28).

**Theorem 1.1.** A randomized policy in upper quantiles earns exactly $v_{k,n}$ times the expected top-$k$ sum for every admissible law. It uses a partition of $[0,1]$ into at most $2k(n-k)-1+k(k+1)/2$ intervals, assigned to states. At a visited state the policy samples its cutoff from the beta law restricted to that state's pieces. A rule with this exact equality can leave slots unused.

**Corollary 5.1.** Replacing the interior cutoffs by their conditional means and accepting the forced suffix fills every slot. It gives a simultaneous lower bound and the label data used in the [horizon comparison](../monotonicity/).

The proof uses finite-dimensional separation, Bellman replacement and interval allocation by matching two moments. It includes approximation of a positive quantile intercept by ordinary bounded laws. The limiting nonlinear system in the earlier paper is a separate question.

## One rejection

Proposition 6.1 determines the ratio by a positive-root recurrence when $n=k+1$. In particular,

$$
0.93365316980676836627063622 < v_{2,3} < 0.93365316980676836627063623 .
$$

Run `python3 -I -B audit/three.py` from this directory to test the polynomial signs, an all-laws lower bound and an upper bound on a four-atom law. The last two checks work directly with the original reward model. The [Lean project](../monotonicity/lean/) also proves this enclosure and the adjacent comparison from three to four observations.

## Typesetting

The [self-contained package](arxiv.tar.gz) contains a single `amsart` source file with its bibliography. In a fresh extraction run the following command. The proof needs no numerical oracle or ancillary program.

```sh
for pass in 1 2 3; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error duality.tex || exit 1
done
```
