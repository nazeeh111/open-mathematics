# Simultaneous bounds on imbalance and row distances in Latin squares

[Paper](joint.pdf) · [Source bundle](joint-arxiv.zip) · [LaTeX](joint.tex) · [Parent problem and prior results](../)

For any order $n$, choose a parameter $1\le K\le\sqrt n$. Up to powers of $\log(2n)$, one square satisfies both bounds

$$
 I(L)\lesssim n^{5/2}\sqrt K,\qquad
 \max_{i<t}|D(i,t)-n(n+1)/3|\lesssim n^{3/2}/\sqrt K.
$$

| Choice | Total imbalance | Largest absolute error |
| --- | --- | --- |
| $K=1$ | $n^{5/2}$ | $n^{3/2}$ |
| $K=\sqrt n$ | $n^{11/4}$ | $n^{5/4}$ |

The rows in this table allow different squares. Both bounds within each row apply simultaneously. Logarithmic factors are suppressed.

**Arithmetic input.** Theorem 1.1 uses the Riemann hypothesis for Dirichlet $L$-functions through Prachar's estimate as stated in [Goldston and Yıldırım, (1.4)](https://doi.org/10.4153/CJM-1998-031-9). The paper cites [Alpöge and Claude](https://alpo.ge/remark.pdf), [Sutherland's independent checks and precise statements 4 and 5](https://math.mit.edu/~drew/grh/) and [Banks's exposition](https://arxiv.org/abs/2612.09198). The external formal proof has not been replayed here. Theorem 2.2 needs only the specified finite prime widths. The earlier [Koukoulopoulos estimate](https://arxiv.org/abs/1405.6592v2) suffices for both conclusions with an additional factor $O_\varepsilon(n^{1/30+\varepsilon})$. This is an unrefereed preprint.

**Gap.** Even the smaller maximum error grows with $n$. At an eligible order the original question requires every distance to be exactly one of two integers. The result gives neither that construction nor an order of nonexistence. The first gap in the saved certificates remains 88.

## Construction

Four directions over the field of three elements separate rows assigned the same slope. Assigning prime widths on intervals controls the average and the largest Fourier sums in different proportions. The last group may have an incomplete class. Its frequencies are permuted, and a monotone correction adjusts the counts in each regular column. Rank assignment gives the first block priority. Integral flows and matchings enforce both Latin conditions.

This adapts the grid, strip and signed movement arguments in [Latin squares of small imbalance](../imbalance.pdf) and uses the four directions from [the paper on phase codes](../phases/). The original problem is due to [Xia, Gomes, Selman and Szeider](https://arxiv.org/html/2603.08322v2). Codex contributed to the construction, manuscript and checks. Three independent Codex readings reviewed the arithmetic and array, rounding, and signed cost arguments. They identified a missing endpoint in the chunk rule and the lower endpoint of a quoted estimate. The final text includes both repairs. These checks are separate from external peer review.

## Verification

Run `python3 -B checks/identities.py` and `python3 -B checks/latin.py`. The first checks 8,442 grid sums, 360,602 comparisons, 2,579 chunk choices including $K=s$, and 504 cross-block bijections. The second constructs full squares, inverts the rows and recomputes every distance. These finite tests exercise the construction using directly checked flows. They do not use the asymptotic bounds to infer feasibility.

| Order | Last class | Strip width | Distance range | $3I$ |
| ---: | ---: | ---: | ---: | ---: |
| 220 | 5 of 5 | 5 | 15352–17082 | 9582256 |
| 262 | 2 of 5 | 6 | 21702–23994 | 18564316 |
| 490 | 7 of 7 | 7 | 76156–82628 | 103258896 |

The [Lean audit](lean/JointCheck.lean) includes the existing lower bound, equality criterion and fold identity. [JointGrid](lean/JointGrid.lean) checks the four directions and the equal-width contribution of coincident slopes at zero and invertible label differences. [JointSign](lean/JointSign.lean) proves both branches of the sawtooth identity including ties and strict monotonicity of the correction on a common integer scale. The asymptotic arguments, including the sampling, Fourier estimates, flow and matching proofs, remain written proofs.

To rebuild the archive run `python3 -B package.py`. Extract the ZIP and follow [the reproduction instructions](ancillary.txt) for the pinned Lean 4.19.0 project and the two test programs. Run `pdflatex -no-shell-escape -halt-on-error joint.tex` three times at the archive root. All 18 pages of that build were visually checked.
