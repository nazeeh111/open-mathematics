# Shortening a straight run in an unrestricted map

A *straight run* here is an interval of at least two columns with both transverse hinges consistently directed $A_j<B_j<C_j$ throughout, or consistently directed in reverse. Within the run all longitudinal hinges on each row point in a fixed physical direction. The outer rows point the same way and the middle row points the opposite way. These are conditions on the prescribed labels alone, using the [checkerboard conversion](README.md#the-layer-order-model). The rest of the input is arbitrary.

If $k$ of the $n$ columns are outside a longest straight run, there is an equivalent fully MV-labeled three-row instance of width at most $\min(n,4k+3)$. When no such run exists set $k=n$. The reduction takes linear time and any folding of the reduced instance lifts to a folding of the input. Together with the [exact longitudinal search](longitudinal-code.md) this gives $O(n)+O^*(45.845^{\min(n,4k+3)})$ time. In particular recognition is fixed-parameter tractable in $k$ and polynomial on inputs with $k=O(\log n)$. Unrestricted inputs may have $k=n$.

## Why a run can be shortened

Write $t=n-k$ for the run length. Its $3t$ cells have a forced relative order. For instance, if $A<B<C$ within columns and $A,C$ increase in rank toward the right, the rightmost $A$ is below the rightmost $B$, which is the lowest $B$. The leftmost $B$ is the highest $B$ and lies below the lowest $C$. Thus the run consists of three successive row lists in its restricted rank order, each monotone in physical column. Reversing the inequalities or the physical direction gives the other cases.

Consider any valid full stack. Mark a boundary inside the run if, on some row, an outside cell lies strictly between the ranks of the two cells flanking that boundary. The open rank intervals for all these row gaps are pairwise disjoint: two successive run cells are consecutive in their row list, and the three row lists are separate. Thus at most $3k$ boundaries are marked. At a run of length $t$ there are $t-3$ internal boundaries with another run column beyond each incident column. When $t>3k+3$, choose one such boundary that is unmarked.

Delete its two incident columns. Along any row let $x_0,x_1,x_2,x_3$ be the ranks of the two deleted cells and their immediate physical neighbors, written in monotone order with $x_1,x_2$ the deleted pair. The new hinge directly connects $x_0$ and $x_3$. It has the same direction as the old two outside hinges and uses their longitudinal page. There is no surviving endpoint in the open middle interval $(x_1,x_2)$. Any other surviving old hinge on this page has either zero or two endpoints inside $(x_0,x_1)$, since it did not cross that old hinge. The same holds inside $(x_2,x_3)$. The hinge matching excludes any shared endpoint with these old hinges. Hence the number of its endpoints strictly inside $(x_0,x_3)$ is even, which rules out a crossing with the new hinge. The three new hinges occupy disjoint row spans. Every other retained direction and page is unchanged after deletion, including beyond the run where the physical shift is even. This proves necessity.

Although the chosen clean gap depends on the fold, the resulting *input* does not. The two end columns survive, and all internal directed patterns repeat with period one. Their MV labels repeat after two columns. Thus deleting any two consecutive interior columns gives the same shorter assignment. Apply the argument until at most $3k+3$ run columns remain, preserving parity. The algorithm emits that final instance directly.

## Lifting a witness

To add an even number of columns back, expand one column of the retained run into an odd number of copies. Replace each of its three cells by a consecutive group of copies in the stack. Within a group use increasing physical column order on right-pointing rows and decreasing order on left-pointing rows. The new internal longitudinal hinges connect consecutive ranks. The copies of each transverse hinge nest because neighboring rows use opposite copy orders. Distinct same-page original hinges have four distinct endpoints and retain their order between groups. The two longitudinal boundaries outside the expanded column retain their page names since the shift is even. The lifted total order therefore satisfies all directed hinges and nonalternation conditions.

## Implementation and verification

The [normal recognition entry point](longitudinal_code.py) now applies the [reduction](run_kernel.py). It scans the adjacent-column directions for a longest constant run of the indicated kind, using a constant number of indices. Let $N$ be the reduced width. The solver can also enumerate the ranks of just the $3k$ outside cells, filling the other positions in the forced run order. It uses this option when $3k\lceil\log_2(3N)\rceil\le5N$, so at most $32^N$ candidates are enumerated. Otherwise it uses the longitudinal decoder. This choice preserves the worst-case exponential bound. In the packed-space model the placement tuple needs at most $5N$ bits when used; the reference Python code uses ordinary arrays and integers.

~~~sh
python3 run_kernel.py --check --solver /path/to/cadical
python3 longitudinal_code.py --census
~~~

The checks exercise all four directed run orientations, both width parities, witness lifting and recognition with either end outside the run. The optional CaDiCaL check compares the original and reduced complete total-order formulas on 16 locally valid completions with outside columns; 13 fold and three are infeasible. The [Lean lemmas](lean/RunKernel.lean) verify the shortcut noncrossing implication, disjointness and counting of the gaps, existence of a clean internal gap and the parity-preserving length bound under repeated legal deletions. The correspondence with the physical hinges and the general witness lift are written proofs.
