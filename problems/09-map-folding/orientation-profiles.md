# Which column orientations guarantee a fold?

Suppose each column has one of the two complete prescribed orders $A_j<B_j<C_j$ and $C_j<B_j<A_j$. Write $s_j=1$ for the first and $s_j=0$ for the second. These two transverse labels per column are part of the ordinary MV input. Let $J=\{j:s_j\ne s_{j+1}\}$.

**Every locally valid longitudinal completion of $s$ folds if and only if $J$ is empty or consists of consecutive boundary indices.** A linear scan recognizes those profiles. The [unrestricted solver](longitudinal_code.py) constructs a folding in linear time on them, for arbitrary prescribed longitudinal directions consistent with local validity. For every other profile the construction below produces a specific locally valid, unfoldable completion. Whether a different completion of such a profile folds still depends on its labels.

## Encoding the remaining choices

Fix the checkerboard convention of the [layer model](README.md#the-layer-order-model). Let $m_j$ indicate that the horizontal hinge in row $B$ points from column $j$ into $j+1$ in rank order. At a vertex, Maekawa parity fixes how the longitudinal directions on its two rows are related. When the transverse direction changes between the columns the two horizontal directions agree; when it stays constant they are opposite. Consequently the horizontal directions on $A,C$ are both $m_j$ across a change of $s$, and both $1-m_j$ elsewhere. The $n-1$ middle bits are free, with no further local condition.

The entire graph of directed hinge comparisons is acyclic for every such completion. When neighboring column orientations differ, their boundary arrows all agree and force one whole triple below the other. When they agree, both triples are ordered alike and the middle arrow points oppositely to the two outer arrows. These inequalities also specify the positions of all six cells. For example, if both columns have orientation 1 and the middle arrow points right, the unique order is $A_{j+1}<A_j<B_j<B_{j+1}<C_{j+1}<C_j$. Reversal of ranks or exchange of the two columns gives the other cases. The adjacent-pair orders agree on their common triple. They can be merged successively into a total order by interleaving the gaps before, between and after those three cells. Hence failure below comes from noncrossing constraints.

## Positive direction and explicit construction

If the change indices are consecutive, trim constant runs at the two ends down to their interface columns. The remaining orientations alternate. Equivalently, each trimming step is an instance of the [uniform boundary deletion lemma](algorithm.md), since opposite longitudinal directions on consecutive rows at a constant orientation boundary encode equal MV labels there.

For an explicit linear-time witness, use the following order for a path of cells with prescribed directions. Start at a physical endpoint and insert each next cell immediately beside its predecessor on the required side. The new hinge has consecutive ranks and previously placed endpoints keep their order. The starting cell is extremal. Indeed every step permanently places the predecessor on the prescribed side of all subsequent cells. Thus one linear scan suffices: list the predecessors that go below all later cells in traversal order, then the last cell, then the other predecessors in reverse traversal order.

Group each trimmed constant run, including its interface column, into one block. In that run form the path order of row $A$ starting at the interface. Use the same order on row $C$ and its reverse on $B$. Place the three rows in consecutive rank ranges in the column's prescribed orientation. Both transverse pages are nested. The interface cells are extremal within their respective row lists, so no private longitudinal hinge straddles any of them. If there are no changes, this one block already provides a full stack.

Otherwise order the remaining representative columns by the path construction, using the middle directions at their boundaries. Expand the end blocks as described and each other column as its prescribed triple. The three hinges in any join nest because the two interface triples are reversals. Joins at nonconsecutive boundaries of the same page inherit disjointness or nesting from the path; adjacent joins use different pages. End-block exposure precludes a private hinge crossing a join. The resulting stack uses all cells and realizes the given labels.

## Negative direction

If $J$ has a gap, two successive changes enclose a constant run of length $L\ge2$. The corresponding substring is $0\,1^L\,0$, or its complement. On the former choose middle directions
$$
m=0^{L-1}\,1\,(L\bmod 2).
$$
Its width is $L+2$. For the complemented profile reverse every rank arrow, including the middle ones. In the full input choose arbitrary middle directions outside this substring and use the local rule to complete all three rows. Any fold restricts to the designated substring, preserving noncrossing (a shift of the first column only permutes the two longitudinal pages).

For $2\le L\le13$ the complete comparison formula is unsatisfiable. The verifier constructs it from the actual hinge directions. It has one Boolean variable per pair of cells; triangle clauses enforce transitivity, unit clauses enforce directed hinges, and clauses for same-page hinge pairs exclude both interleavings of their endpoints. CaDiCaL produces an LRAT proof for each of the twelve formulas, independently replayed by the [Lean checker](lean/CheckGuardLRAT.lean).

For $L\ge14$, columns 1 through $L-1$ of the substring form a [forced-order straight run](run-kernel.md). Its length is $t=L-1$ and exactly three columns lie outside it. Since $t>3\cdot3+3$, the clean-gap lemma permits deletion of two interior run columns from any putative fold. The middle word loses two zeros, the final bit keeps its parity, and the shortened assignment is exactly the one above at $L-2$. Induction excludes a fold at every length. The substring itself is a minimal forbidden contiguous instance: either endpoint deletion leaves a profile with at most one change, whose every locally valid completion folds.

## Reproduction

From the problem folder, run:

~~~sh
python3 orientation_profiles.py 011110
python3 orientation_profiles.py --check --solver /path/to/cadical --lrat-checker /path/to/check-guard-lrat
~~~

The first command returns the failing physical MV assignment. The second checks full folding witnesses for every completion of the universal profiles through width six and replays all twelve exclusions. The all-length reduction and packet construction are written proofs.
