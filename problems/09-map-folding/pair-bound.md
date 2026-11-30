# Exact search by pairs of strip orders

A completely labeled $3\times n$ static map can be recognized in $(729/4)^{n+o(n)}$ time and polynomial space. The search enumerates pairs of compatible strip orders and calls the cut-based merger at full width. The search uses [Morgan's layer-order model](https://erikdemaine.org/theses/tmorgan.pdf#page=10) and the same restriction and insertion argument as the [column-prefix search](general-bound.md), in the tradition of [Lunnon's map-fold enumeration](https://doi.org/10.1093/comjnl/14.1.75).

## Prefix search

At depth $k$, work with the first $k$ columns. Keep an upper-strip order for rows 1 and 2 and a lower-strip order for rows 2 and 3. Each order satisfies all directed comparisons and same-page noncrossing constraints in its strip. Their middle-row subsequences must agree. Begin with the empty pair. Insert the two new cells in every possible way into each strip order, preserving its old subsequence. Retain all pairs of valid insertions with the same new middle subsequence.

The restrictions of any valid full order to these strips satisfy those tests at every depth. Deleting the last physical column gives a unique parent for each retained pair, so the search visits each pair exactly once at its depth. A full pair is a candidate for a full layer order. The [cut-based merger](cut_merge.py) decides whether a full layer order extends both sequences and constructs one when it exists. Such an extension automatically respects all prescribed directions because every hinge belongs to at least one of the two strips. Thus accepting the first mergeable pair, or rejecting after the search exhausts the pairs, is exact.

## Counting paired prefixes

For a width-$k$ prefix, there are at most $k^2 4^k$ middle-row orders. The [middle-path code](general-bound.md#counting-valid-orders-at-a-depth) records the two endpoint ranks and the two open/close words of its longitudinal pages. The decoded page matchings reconstruct the middle path. This applies to either strip projection and therefore to their common middle order.

Fix one middle order. In each strip the transverse hinges form a perfect matching between the middle row and the outer row, on a single page. The given labels determine whether each fixed middle occurrence opens or closes its transverse hinge. The $k$ middle occurrences divide the strip order into $k+1$ gaps, including the ends. Every outer occurrence opens or closes its transverse hinge.

Within one gap, all outer closings must precede all outer openings. Otherwise, among the outer events in that gap there is an opening immediately followed by a closing. The noncrossing stack matches these events to each other, although both endpoints are outer cells and each requires a middle mate. Hence for each gap a count of outer closings and a count of outer openings determine the gap's entire event word. Together with the known middle events, these counts determine the transverse matching by LIFO, assigning each outer event the physical column of its middle mate. Therefore each valid strip order has a unique decoding from its counts.

The $2(k+1)$ counts are nonnegative and sum to $k$, giving at most $\binom{3k+1}{k}$ count vectors. Direction and noncrossing requirements can rule some vectors out. Both strips together contribute at most $\binom{3k+1}{k}^2$ vectors for a fixed middle order. The number of pairs at depth $k$ is at most
$$
k^2 4^k \binom{3k+1}{k}^2
  \;=\; O^*((729/4)^k),
$$
since $\binom{3k+1}{k}=O((27/4)^k)$ by the standard binomial coefficient bound or Stirling's formula. Here $O^*$ suppresses only polynomial factors.

There are polynomially many possible insertions per pair and each strip-validity test takes linear time in its order. The depth-first search through all levels therefore costs $O^*((729/4)^n)$ before accounting for full-pair merging. At full width, the merger has polynomial-size cut domains and recursively uses balanced separators of size $O(\sqrt{m})$ on induced subgraphs of $m$ variables. The constraint graph is planar: draw the lower row's longitudinal edges as the two pages of its valid projected order and join consecutive lower layers on the spine. Finding separators by exhaustive subset enumeration and then enumerating their cut assignments both cost $n^{O(\sqrt m)}$ at that node. Along any recursion path the sum of the separator-size bounds is $O(\sqrt n)$, since child subproblem sizes shrink by a factor at most $2/3$. Summing across branches gives overhead $2^{O(\sqrt n\log n)}$ per full pair. Thus the total bound is $(729/4)^{n+o(n)}$. The depth-first iterators and merge recursion retain polynomially many cells, candidate insertions and cut assignments at once.

## Reproduce

Run [pair_solver.py](pair_solver.py) in this directory with the [repository label convention](README.md). The result is one bottom-to-top full order in zero-based row-major IDs, or the word **infeasible**.

~~~sh
python3 pair_solver.py 6 111101110110101110111011011
python3 pair_solver.py 6 001010000111101000010000110
~~~

An independent enumeration of full layer orders agreed with the solver on every assignment through three columns. This covered 4, 128 and 4,096 assignments and found 4, 32 and 252 feasible assignments respectively. A directed enumeration also agreed on 143 distinct sampled locally valid four-column assignments, including six infeasible ones. The solver found a witness for the first six-column example and rejected the second, as well as the [thirteen-column constructive-disjunction obstruction](split-closure.md).
