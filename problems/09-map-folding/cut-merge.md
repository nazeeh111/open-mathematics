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

## Check

Run `python3 cut_merge.py 1 2 3 4`. The check enumerates all full orders independently and compares their projections with every pair of valid strip orders that agrees on the middle row. The numbers of merging/nonmerging pairs at those four lengths are $4/0$, $32/0$, $600/0$ and $6432/32$. Every returned stack is verified against the independent enumeration.

The merge algorithm still takes two orders as input. The [general search](pair-bound.md) enumerates candidate pairs for the original MV-only problem and accounts for their number separately.
