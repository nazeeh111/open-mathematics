# Stable-pair counts and rotation cuts at order eight

An order-eight profile with at most 44 stable pairs has at most **261 stable matchings**. Consequently a profile reaching 268 requires at least 45 distinct man–woman pairs that occur in stable matchings. Along a maximal rotation chain every participating man gains one new stable partner each time he moves. If every rotation is a swap and there are $t$ rotations, the stable-pair count is $8+2t$, so at least 19 swaps are required in this case.

For the calculation, let $g(d)=\sum_{i=1}^{d-1}h_i$ for the weights of Ghorbani and Mnich. Their Theorem 1 bounds the count by the exponential of half the sum of $g(d)$ over participants, where $d$ is a participant's number of stable partners. The weights are decreasing, so at fixed total $E$ of stable pairs the sum on either side is maximized when degrees differ by at most one. Write $E=8d+r$ with $0\le r<8$. Then
$$
B(E)=\left\lfloor\exp\{8g(d)+r h_d\}\right\rfloor
$$
bounds the count, omitting the last term at $r=0$. The attached script evaluates the exponential with rational Taylor bounds and the seven integer-scaled weights from the source. It obtains $B(44)=261$, $B(45)=274$ and $B(64)=545$. These are finite consequences of the published preprint theorem. [Ghorbani and Mnich, Theorem 1 and Table 2](https://arxiv.org/html/2611.06494v1)

For a rotation $v$, split ideals by inclusion of $v$. The resulting intervals have posets $P\setminus\downarrow v$ and $P\setminus\uparrow v$, respectively. After normalization either interval is realized by a no-revisit subhistory on the same eight men, obtained by eliminating the forced ideal first and leaving the excluded upset until last. Its stable-pair count is eight plus the total cycle lengths of the remaining rotations. Put $E_+,E_-$ for these two counts. If $v$ has length $l$, the sum is the original stable-pair count plus $8-l$ plus the lengths of the rotations incomparable with $v$. Consequently the two branch counts sum to at most $B(E_+)+B(E_-)$. [Ghorbani and Mnich, Proposition 2.5 and Lemma 3.6](https://arxiv.org/html/2611.06494v1)

The calculation yields the following sufficient conditions. Each table row gives an upper bound for *every* order-eight profile satisfying that row at some rotation cut. Lengths seven and eight preclude an incomparable rotation, since such a rotation needs at least two remaining men. A length-six cut with no incomparable rotation has combined edge budget at most 66.

| Combined edge budget at most | Both branches have at least this many stable pairs | Maximum of the numerical bound | Applicable cut |
|---:|---:|---:|---|
| 64 | 25 | 260 | Any length-eight rotation with that balance |
| 65 | 26 | 267 | Any length-seven rotation with that balance |
| 66 | 29 | 265 | Any length-six rotation comparable with every rotation, with that balance |

For sharper profile-specific checks, apply the degree bound to the actual degrees in each branch. Connected components of the remaining exchange graph on men use disjoint sets of women and can be bounded separately. For components of sizes one through six the script also uses the known or reported maxima $1,2,3,10,16,48$. In particular, if both branches have every component of size at most six, then each branch has at most 100 matchings: the largest block products for $6+2$, $5+3$, $4+4$ and $3+3+2$ are 96, 48, 100 and 18. Projections of any feasible matching to different components determine it. [Small-order literature and status, §1.2](https://arxiv.org/html/2611.06604v1) and [Xiu's order-six certificate](https://hexagonmath.org/2610.00262v2)

Run `python3 cut-ranges.py` from this folder. On the canonical profile, choosing the best successive rotations and permitting up to zero, one, two, three or four cuts gives bounds 545, 454, 374, 286 and 268, respectively. The evaluator uses only the remaining component structures, their stable degrees and the small-order caps at each leaf. The existence of such an effective cut tree for every order-eight profile remains unproved.
