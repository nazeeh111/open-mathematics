# Nearly linear maximum distance error in Latin squares

[Paper](kernels.pdf) · [LaTeX](kernels.tex) · [Source bundle with checks](kernels-arxiv.zip) · [Problem and other results](../)

For each order $n$ we construct one Latin square in which every pair of distinct rows satisfies

$$
\left|D(i,t)-\frac{n(n+1)}3\right|\le Cn(\log(2n))^C.
$$

**Arithmetic input.** Theorem 1.1 uses the Riemann hypothesis for Dirichlet $L$-functions, as in the [prime list lemma](../joint/widths.tex) of the earlier paper. The external proof is credited to [Alpöge and Claude](https://alpo.ge/remark.pdf). See [Sutherland’s verification records, statements 4 and 5](https://math.mit.edu/~drew/grh/) and [Banks’s exposition](https://arxiv.org/abs/2612.09198). That proof was not replayed here. With the older [Koukoulopoulos estimate](https://arxiv.org/abs/1405.6592v2) we obtain $O_\varepsilon(n^{16/15+\varepsilon})$ instead. Theorem 2.2 works directly with the listed finite widths.

**Scope.** This improves the exponent $5/4$ in the [earlier maximum bound](../joint/). The earlier paper still gives better estimates for the sum of absolute errors. The squares in the two results can differ. For $n\equiv 1\pmod3$ equality in the imbalance bound requires every distance to be either $a=(n(n+1)-2)/3$ or $a+2$. The new error allowance grows with $n$. The question of [Xia, Gomes, Selman and Szeider](https://arxiv.org/html/2603.08322v2) remains open, beginning at order 88 in the current certificate list. This is an unrefereed preprint.

## Method

An increasing change of variable introduces a second frequency in the folded grids. Reindexing that frequency replaces the unequal prime widths by their mean for pairs with equal slopes. The changes sum to zero along two different indices, which keeps both row and column counts under control.

To round the real entries, the construction repeatedly smooths the proposed ranks and solves a linear system at each threshold so the expected row and column counts are exact. Identical entries in certain groups of at most three rows move together. This preserves ties until an integral flow and a decomposition into perfect matchings impose the Latin conditions.

The proof uses the [phase construction](../phases/), the [earlier folded array](../joint/) and the [strip argument](../paper/parts/strips.tex). Codex assisted with developing the argument, writing and checking it. Three fresh Codex reviews covered the distance calculation, the initial smoothing and the successive sampling and rounding. They also tested individual identities and finite cases. These checks are separate from external refereeing.

## Reproduction

Use Python 3.11 or later with assertions enabled. [The response tests](checks/response.py) use exact rational arithmetic and the standard library. [The finite replay](checks/replay.py) also uses NumPy, tested with 2.3.5.

~~~sh
python3 -B checks/response.py
python3 -B checks/replay.py
~~~

The rational checks cover 384 sign integrals and 30 weight identities. The replay checks corrected probabilities on a finite threshold grid. It then uses integer flows, colors the edges, inverts the rows, checks every row and column and recomputes every ordinary distance.

| Order | Last class size | Sampling widths | Final strip width | Flow demand | Entries moved across boundaries | Distance range | $3I$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 220 | 5 | 9 | 27 | 574 | 702 | 13782–18622 | 33488560 |
| 262 | 2 | 9 | 32 | 702 | 819 | 20018–26164 | 60094552 |
| 608 | 3 | 48, 24 | 75 | 2765 | 3344 | 111902–135444 | 1151226504 |

These examples test the mechanics at small sizes. After unconstrained first draws at small orders, a narrower second kernel sometimes produced a negative probability increment. Such runs were rejected. The order-608 test uses unequal widths 29 and 31 and conditions its first draw to stay in the same bin within one rank of the old center. The written large-order proof uses full continuous distributions and independent draws. The finite probes do not justify the asymptotic estimates.

[The Lean audit](lean/KernelCheck.lean) includes the earlier Latin and equality results, the folded distance identity and the four-direction calculation. [Transport](lean/Transport.lean) proves the reindexing and weight identities under their finite hypotheses. [Marginal](lean/Marginal.lean) checks the two marginal equations given the potentials, compatibility, the quadratic form, the common shift of tied entries and signed perturbation bounds. The analytic estimates, existence of the potentials, concentration and final rounding proof remain on paper.

Run `python3 -B package.py` to rebuild the ZIP. The [ancillary instructions](ancillary.txt) include the Lean 4.19.0 build with pinned mathlib. At the archive root run `pdflatex -no-shell-escape -halt-on-error kernels.tex` three times. All 17 pages of the archived build were visually checked.
