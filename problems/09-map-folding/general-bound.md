# Exact polynomial-space search in $O^*(432^n)$ time

For the static $3\times n$ decision problem with all mountain–valley labels supplied, a depth-first search over column prefixes takes $O^*(432^n)$ time and polynomial space. The notation $O^*$ suppresses factors polynomial in $n$. The search uses the layer-order criterion in [Morgan, *Map Folding*, §1.1.3](https://erikdemaine.org/theses/tmorgan.pdf#page=10). Insertion and depth-first enumeration of map foldings have classical precedents in [Lunnon, *Multi-dimensional map-folding*](https://doi.org/10.1093/comjnl/14.1.75).

## Search and correctness

In a width-$k$ prefix, keep only the cells in the first $k$ columns and the hinges between them. Restricting any valid order to those cells preserves the mountain–valley comparisons and the relative order of the four endpoints of every retained same-page pair. Thus the restriction is valid.

Start at the empty order. At each step, insert the three distinct cells of the next column at all choices of three new layer positions, trying all six orders of the new cells. Retain an extension if it obeys the hinge directions and has no alternating pair on one page. For the check, read the order from bottom to top. The lower endpoint of a directed hinge pushes the identity of its upper endpoint onto the matching page's stack. Its upper endpoint must then pop that same identity. All stacks must end empty. The stack rule forbids closing beneath an unmatched arc and therefore enforces both the directed hinges and the same-page crossing condition.

Every valid full order occurs in this tree because all of its prefix restrictions are valid. Each valid order at each depth occurs exactly once because deleting the last physical column determines its unique parent. A complete branch returns a valid layer order.

## Counting valid orders at a depth

Fix the input labels on a $3\times k$ prefix with $k\ge 1$. Encode any valid order with three kinds of data.

1. **The middle row's order.** Retain just the $k$ middle cells and number their layer positions from bottom to top. Their along-row hinges form a path with alternating pages. On each of the two pages, mark every participating position as opening or closing its hinge, using at most $2k$ bits across the two pages. Record the positions occupied by the two physical endpoints of the path. These positions specify the missing page incidences, since the missing page of each physical endpoint is fixed by its column. The noncrossing stack rule recovers both matchings on the rank positions. Their union is the middle-row path. Following it from the recorded position of column one recovers the physical column at every middle-row rank. This gives at most $k^2 4^k$ codes. For $k=1$ there is a unique middle order.
2. **The row word.** For each successive layer, record which of the three rows contains it. There are at most $3^{3k}=27^k$ such words. Together with the middle-row order, this fixes the physical identity of every middle layer.
3. **Outer-row hinge status.** Each outer layer is incident to exactly one row-to-row hinge. Give it one bit to specify whether it opens or closes that hinge, for at most $2^{2k}=4^k$ choices. At a known middle layer, the supplied labels prescribe whether it is the lower or upper endpoint of its hinge on each of the two transverse pages. Thus the schedule of openings and closings on these two pages is known for all layers. Stack matching assigns to every outer layer its middle-row mate and hence its physical column.

The decoding is unique for any code that comes from a valid order. The three bounds multiply to $k^2\,4^k\,27^k\,4^k=k^2 432^k$. The count uses the directions of the supplied row-to-row hinges at the middle cells.

There are $6\binom{3k+3}{3}$ candidate extensions per retained order, and each check takes linear time in the prefix size. Summing these costs over depths gives $O^*(432^n)$. The depth-first implementation keeps one prefix per depth and precomputes the hinge incidence for each width. Both tables use $O(n^2)$ words in total, including on inputs for which every branch must be explored.

## Reproduce

Run [prefix_solver.py](prefix_solver.py) in this directory. Cell IDs are zero-based in row-major order, and the labels follow the repository's [hinge convention](README.md).

```sh
python3 prefix_solver.py 6 111101110110101110111011011
```

The solver prints one bottom-to-top order for a feasible input, and `infeasible` when the search exhausts all valid prefixes.

For $n=1,2,3$, the solver's complete witness sets were checked against the layer-order enumeration in [strip_join.py](strip_join.py) on all 4, 128, and 4,096 assignments respectively. The two enumerators agreed on all 6, 60, and 1,368 witnesses.
The solver also agreed with the directed order enumeration in [obstruction.py](obstruction.py) on 78 sampled locally valid four-column assignments and two six-column examples. These included four infeasible four-column assignments and one infeasible six-column assignment.
