# Merging arbitrary prescribed strip orders by cuts

Suppose $U$ and $V$ are individually valid orders of the upper two-row strip $A,B$ and the lower two-row strip $B,C$, written bottom to top. If their middle-row subsequences differ, a merge is impossible. Otherwise the existence of a full order extending both can be decided, and a witness constructed, in $2^{O(\sqrt n\log n)}$ time and polynomial space. This result applies to arbitrary prescribed orders, including those with nonconsecutive physical runs in a gap.

## An exact binary constraint problem

Number the cuts of $U$ from 0 to $2n$, where cut $t$ follows exactly $t$ cells. Use one variable $t_j$ for the cut containing $C_j$. Its domain consists of the cuts between the preceding and succeeding middle cells in $V$, using the exterior cuts at the ends. Between successive C cells of $V$ impose a weakly increasing cut constraint. To reconstruct the full stack, insert the cells at each cut in their $V$ order. This gives exactly the shuffles extending $U$ and $V$ before checking noncrossing.

For each longitudinal side $s$ and cut $t$, let $F_s(t)$ be the set of longitudinal hinges of $U$ open at that cut. A hinge with endpoints at zero-based ranks $a<b$ belongs to $F_s(t)$ exactly when $a<t\le b$. For the longitudinal hinge joining $C_j,C_{j+1}$ on side $s$, impose

$$
F_s(t_j)=F_s(t_{j+1}).
$$

Indeed, a hinge of $U$ alternates with this new hinge exactly when it contains one of its endpoints. The equality therefore excludes every crossing between the new hinge and all the retained hinges on its side. It works unchanged when both C cells are inserted at the same cut. All longitudinal crossings involving two C hinges are already excluded by $V$. The transverse matchings of $A,B$ and $B,C$ use different pages and keep their respective orders. Every prescribed hinge direction is respected by the two restrictions. This proves both directions of the formulation. [Lean cut and insertion lemmas](lean/StripCuts.lean) · [Static model](README.md#the-layer-order-model)

## Why the constraint graph is planar

The graph on the $n$ variables has edges along the physical C row and between consecutive cells of the C layer sequence in $V$. To draw it, place the C cells on a line in their $V$ order, drawing consecutive layer edges on that line. Draw the physical hinges between consecutive columns as semicircles in alternating half-planes, according to column parity. Their endpoints do not alternate on either side because $V$ is valid. Duplicate undirected edges may be kept just once. Although the domains are cut positions in a different strip, the constraint graph is planar.

On a remaining induced graph of $m$ vertices, remove a balanced separator of at most $\sqrt{8m}$ vertices, leaving components of size at most $2m/3$. Try every assignment on the separator consistent with the ancestor separators, then solve its components independently. The product of domain sizes along any root-to-leaf separator chain is at most $(2n+1)^{O(\sqrt n)}$, since the separator sizes have a geometrically decreasing sum. There are polynomially many recursion-tree nodes, and a depth-first implementation can reuse space between trials. A separator may be found using a planar-separator algorithm, or by exhaustively testing candidate sets in increasing size, still within the same time bound. The reference implementation precomputes this structural decomposition and returns the cuts of one successful assignment. [Lipton and Tarjan, *A Separator Theorem for Planar Graphs*](https://doi.org/10.1137/0136016) · [Implementation](cut_merge.py)

The planar graph can contain large grid subgraphs. For $n=k^2$, trace $k$ full sweeps of $k$ lanes in alternately increasing and decreasing lane order. Treat each lane crossing as a C cell and form its layer order by lane, reversing physical index order in every other lane. This is a valid stamp folding by the [unit-step construction](universal-order.md#constructing-the-stack). Each pair of neighboring lanes in each sweep supplies a physical edge; consecutive sweeps within each lane supply layer-order edges. These give a $k\times k$ grid. A valid $B,C$ strip is obtained by placing a reversed copy of this C order as a separate B block followed by C, so that all transverse hinges nest. This example explains why the physical width alone does not imply a constant treewidth for this graph. It gives no lower bound for all algorithms on the resulting constraint problem.

## Local support for a cut

Before separator search, the implementation deletes a cut value when some neighboring variable has no compatible surviving cut. It repeats until a domain empties or no further deletion is possible. Each deletion is sound because any complete assignment would supply a supporting neighbor value. The queue processes a polynomial number of updates since every domain shrink deletes at least one of at most $n(2n+1)$ values.

A surviving value can still be impossible. In the [six-column fixture](ac_fixture.py), the two prescribed orders are

```text
upper   5  2  1  0  3  4 10  9  6  7  8 11
lower  17 14 15 16 10  9  6 12 13  7  8 11
```

Cuts count the upper-strip cells below an inserted lower cell. All cuts from 0 through 6 survive for cell 17. Exactly 0, 1, 2, 3, 4 and 6 occur in full merges. Suppose cell 17 used cut 5. Cells 14, 15 and 16 would all have to use cut 5 or 6, in nondecreasing order. Cell 13 is at cut 9. The odd-side hinge $(13,14)$ would cross $(3,4)$ if 14 used cut 5, so all three must use cut 6. But then the even-side hinge $(16,17)$ would cross $(4,5)$, whose active cuts include 5 and exclude 6.

To reproduce the comparison, run `python3 ac_fixture.py`. The direct oracle enumerates the 210 nondecreasing quadruples of early cuts from 0 through 6. The last two cuts are both forced to 9. It checks every merged order against all four pages. This refutes greedy commitment to an arbitrary surviving cut. Whether nonempty domains always imply the existence of *some* solution remains unresolved.

### Restricting every cut to its least or greatest surviving value

With only two choices per cell, every forbidden pair of choices is a binary clause and the remaining merge problem can be decided by 2-SAT. This restriction loses valid merges even when applied *after* pruning. A nine-column example has the following prescribed orders.

```text
upper   0  6  7 16 17  8 15  1  4 13 10 11 12  3  2  9 14  5
lower  24 26 25 16 17 15 22 13 10 11 12 21 20 19 18  9 14 23
```

In physical column order, the surviving domains are the inclusive intervals $[13,15], [13,15], [13,15], [13,14], [8,9], [17,18], [0,2], [0,3], [0,3]$. The cuts $(13,13,13,13,9,17,2,2,2)$ give a full noncrossing stack. Suppose instead each variable uses an endpoint of its domain. The table lists every compatible pair of endpoints along five consecutive physical hinges, obtained by comparing the upper-strip active sets on the relevant page and applying the adjacent layer-order inequality when present.

| Columns | Compatible pairs of extremal cuts |
| --- | --- |
| 2, 3 | (13,13), (15,13) |
| 3, 4 | (13,9), (14,8) |
| 4, 5 | (8,18), (9,17) |
| 5, 6 | (17,2), (18,0) |
| 6, 7 | (0,0) |

Column 3 is forced to cut 13, forcing cuts 9, 17 and 2 at columns 4 through 6. The last hinge instead forces cut 0 at column 6. The [fixture](cut_extrema.py) computes the domains, verifies the exhibited witness, and also checks all 512 choices of extrema directly against the full-stack criterion. It concerns these two strip witnesses. It leaves open algorithms that represent the interior domain values or choose different strip witnesses for the same mountain–valley labels.

## Check

Run `python3 cut_merge.py 1 2 3 4`. The check enumerates all full orders independently and compares their projections with every pair of valid strip orders that agrees on the middle row. The numbers of merging/nonmerging pairs at those four lengths are $4/0$, $32/0$, $600/0$ and $6432/32$. Every returned stack is verified against the independent enumeration.

The merge algorithm still takes two orders as input. The [general search](pair-bound.md) enumerates candidate pairs for the original MV-only problem and accounts for their number separately.
