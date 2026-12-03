# First and last rejection cannot repair any nine-draw optimum

With two selections and nine draws, deleting the first rejection with probability $t$ and the last with probability $1-t$, with this choice made independently of the long word, fails to preserve the long guarantee for every $t\in[0,1]$ and every optimal long flow. The projected eight-draw [ordered-cut score](../../README.md) loses at least $0.0119477423$. The full threshold score is at most the ordered-cut score, so the obstruction also applies to full coverage. A mixture that uses interior rejection ranks [can repair every optimum at this pair](../README.md).

## Rank-mixture dual

Fix a long flow $x$. For rejection rank $d$ and a short normalized cut $c=(p,q)$, let $A_{c,d}=L_c(D_d x)/B_{n,k}(q)$, where $D_d$ deletes rank $d$. For any nonempty allowed set of ranks $I$, the best rank mixture has value
$$
\sup_{w\in\Delta(I)}\inf_c\sum_{d\in I}w_d A_{c,d}
=\inf_{\lambda\ {\rm finite}}\max_{d\in I}\sum_c\lambda_c A_{c,d},
$$
where $\lambda$ is a probability distribution over finitely many short cuts with $q>0$. To see the reverse inequality, take a trial ratio strictly above the left side. No rank mixture satisfies all the cut inequalities. The rank simplex is compact, so a finite subfamily already fails. Finite linear programming duality applied to that subfamily yields a cut mixture with worst-rank expected payoff strictly below the trial ratio. For the two endpoint ranks, the primal checks an intersection of intervals in $t$. A strict obstruction on that interval needs at most two cuts.

## Exact witness

Use the following single mixture simultaneously for every long flow in the [certified coordinate box](../README.md).

| Short comparator | Layer | Weight |
| --- | ---: | ---: |
| 10000100 | $139/1000$ | $53/100$ |
| 00000011 | $46/100$ | $47/100$ |

Deleting a fixed rejection rank removes the corresponding column of the long rectangle. The verifier uses the coordinate box to maximize the resulting affine mixture separately at each extreme. The upper bounds are $0.8553785987$ when deleting the first rejection and $0.8554132825$ when deleting the last, both strictly below the exact certified lower bound on the nine-draw value. Every mixture of the two ranks has its score bounded above by the larger of those expectations.

Run `python3 verify.py` from this directory. The standard-library replay uses exact rational arithmetic. The two cuts were discovered by solving the two-variable rank mixture LP against the short cut oracle and rounding the active cuts and weights.
