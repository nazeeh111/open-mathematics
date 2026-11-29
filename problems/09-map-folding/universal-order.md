# Realizing every order of fixed marked cells

For every $k\ge1$ there is **one** fully labeled $3\times(4k^2-3)$ map with $k$ fixed marks in the middle row whose projections over valid folds include all $k!$ orders. Both the labels and the marked columns are independent of the requested order. Conversely, a row that realizes every order of $k$ fixed marks needs $\Omega(k^2)$ columns, even if the labels may change with the order. Together these bounds give the asymptotically optimal length of such a construction. [Lower bound using crossing numbers](order-lower.md)

## Constructing the stack

It suffices first to construct one row. Put $U=2k+2$, $H=U+1$, and $N=1+2U(k-1)$. Mark columns $0,2U,\ldots,2U(k-1)$. Prescribe the same rank comparisons between consecutive physical columns for every requested permutation: $U$ increasing steps followed by $U$ decreasing steps, repeated $k-1$ times. Checkerboard parity converts each comparison to the prescribed mountain or valley label.

Use an integer walk with unit steps. Think of the integer heights as corridors, with lane $h$ separating heights $h-1$ and $h$. Each step of the walk crosses one lane and denotes one physical cell of the strip. Order all cells by increasing lane number; within an even lane use increasing physical index, and within an odd lane use decreasing physical index.

**Why this is always a noncrossing stack.** A hinge between successive cells in the walk is at their shared corridor height $h$. Both its cells cross lanes in $\{h,h+1\}$. Two hinges on the same folded side have the same physical index parity, hence shared corridor heights of the same parity. If those heights differ, their lane pairs are disjoint and ordered. At equal heights a hinge using just one lane has consecutive positions on that lane, hence in the layer order. Otherwise both hinges span the two lanes. The two endpoints of the earlier physical hinge precede the other hinge's endpoints in physical index. Since the lane directions are opposite, their intervals in the layer order nest. These cases exclude alternation. The [Lean lemma](lean/UniversalOrder.lean) checks this argument for every integer unit-step walk.

Give mark $i$ the target lane $2r_i$ where $r_i$ is its requested one-based rank. Start with a downward crossing of the first mark's lane. For consecutive marked lanes $P,Q$, start just below $P$ and append two sweeps.

1. Recross $P$ upward, then cross $P+1,\ldots,H$ upward. On the visit to the even lane $H-1$, add $P-2$ extra crossings by oscillating across that lane. Their number is even, so the walk continues upward. This sweep adds $H-P+1+(P-2)=U$ cells. Each is higher in the layer order than its physical predecessor, including the first recrossing of the even lane $P$.
2. Recross the odd lane $H$ downward. Add $Q-2$ extra crossings there, and continue downward through $H-1,\ldots,Q$. This adds $H-Q+1+(Q-2)=U$ cells, all decreasing in layer order. The last cell is the downward crossing for the next mark.

This constructs a stack with all prescribed comparisons. The number of new cells between consecutive marks is fixed, regardless of $P,Q$, and the distinct mark lanes impose exactly the chosen order. The one-cell case uses only the initial crossing.

For three rows, replace the cell of column $j$ with a consecutive block of its three cells. Order the rows from top to bottom in array coordinates for even $j$ and reverse that internal block order for odd $j$. Use the one-row comparisons on all three rows. Vertical comparisons within the blocks alternate by column, giving fully specified seams. Along-row hinges projecting to one original hinge nest because the adjacent blocks have reverse orders. Hinges projecting to different same-side original hinges inherit disjointness or nesting. On each transverse side, hinges stay within distinct blocks. This is a valid three-row witness, with the same projection onto the marked middle cells. It is enough that the constructed witnesses have this block form; other folds may interleave their columns.

## Why spacing the marks a fixed distance apart does not suffice

Jia and Zhao consider a strip with unassigned creases and a specified order on a subset of its squares. Their claimed spacing criterion would permit every permutation when there are three unmarked cells between consecutive marks. In the static total-order model this implication already contradicts a finite count. [Jia and Zhao, §1 and Theorem 3.2](https://doi.org/10.3233/ATDE220012)

Take $k=1024$ and $N=4k-3=4093$, with marks on one-based cells $1,5,\ldots,4093$. Every realizable stack on a row of $N$ cells can be encoded by the layer positions of its two physical endpoints and two words of at most $N$ bits. The endpoint positions specify the missing incidences on the two longitudinal sides. At the other positions the bits record opening and closing of the hinge on that side. Each side's matching is recovered by a stack, and tracing their union from the recorded first physical endpoint recovers the entire labeled row. Thus there are at most $N^2 4^N$ full orders even when the MV labels are unrestricted. But $1024!$ has 8,770 binary digits and $4093^2 4^{4093}$ has 8,210. Some permutations of the designated squares cannot extend. The quadratic lower bound above strengthens this counting obstruction.

Classical work on stamp folding and meanders concerns precisely these noncrossing layer orders. The construction here addresses the positions of the marks and fixes the labels before choosing a permutation. [Koehler, *Folding a strip of stamps*](https://www.sciencedirect.com/science/article/pii/S0021980068800481) · [Legendre, *Foldings and Meanders*](https://arxiv.org/abs/1302.2025)

## Reproduction and the unresolved reduction

Run `python3 universal_order.py --check-through 6` to generate and check every order for one through six marks. The checker reads independently generated MV labels, tests all four sides for crossings, and checks the projected order. For a single example, `python3 universal_order.py 3 1 4 2` emits the labels, mark IDs and a full witness. [Code](universal_order.py)

A reduction from Betweenness needs all its tests to constrain the **same** order. This map supplies the freedom to choose that order at polynomial cost. It accepts every choice, so it supplies no way by itself to require any of the input triples. A proposed construction still has to force the test occurrences to agree on each variable and preserve exactly the satisfying arrangements in the full rectangle. Neither the existence of these witnesses nor the lower bound on their required row length classifies unrestricted recognition.
