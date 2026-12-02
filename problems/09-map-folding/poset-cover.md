# How many partial orders does it take to describe all folds?

For a fixed, fully labeled three-row map let $F$ be its set of valid bottom-to-top orders of the named cells. Consider an exact representation of $F$ as a union of families of linear extensions of finite partial orders. Each term may have auxiliary elements that are deleted after taking the extension. At every **even** width the minimum number of terms is exactly $|F|$. At every odd width at least three, each term covers at most four orders. In fact, the minimum at any width equals the number of connected components of the graph of valid adjacent swaps described below. An empty family represents an unfoldable input.

There is an elementary infinite family of fully labeled $3\times n$ maps, for $n=8t$, on which an exact representation requires at least $4^t=2^{n/4}$ terms. This bound applies even when the partial orders use auxiliary elements. It concerns representations of all folding orders. A recognition algorithm only needs to determine whether one exists.

## Adjacent ranks

On any page the hinges form a matching: a cell has at most one incident hinge on that side of the folded square. Suppose consecutive cells $u,v$ in a valid order both have a hinge on the same page. If the two hinges coincide, interchanging $u$ and $v$ reverses a prescribed direction. Otherwise the two hinges have four distinct endpoints. In the cyclic order of just these four endpoints, $u$ and $v$ are adjacent and belong to different edges. Swapping them toggles whether the two pairs alternate. To see this, start a cyclic reading with $u,v$ and name their edges $e,f$. The two remaining labels are either $e,f$ or $f,e$; interchanging the first two changes an alternating word to a nonalternating word or vice versa. Since the original order was valid, the new one crosses on that page.

Conversely, if the two cells share no page, exchanging their adjacent ranks preserves the direction of every hinge and the relative order of the endpoints in every same-page crossing test. Such a swap always gives another fold of the same assignment. This gives an exact local criterion.

For even $n$, the longitudinal hinges across the boundaries after columns $0,2,\ldots,n-2$ form a perfect matching on one page. All valid orders are therefore isolated. For odd $n\ge3$, an interior-column cell has both longitudinal incidences. Two cells lacking a common longitudinal incidence must belong to opposite end columns. To lack a common transverse incidence they must also belong to opposite outer rows. Thus only $\{A_0,C_{n-1}\}$ and $\{C_0,A_{n-1}\}$ can swap. These disjoint pairs can swap exactly when adjacent. Swapping one leaves the two positions of the other unchanged. Every component therefore consists of one order, two orders, or the four orders obtained by two independent swaps. At $n=1$ only the outer-row pair can swap.

## From swaps to partial orders

The linear extensions of a finite partial order are connected by swaps of adjacent incomparable elements. Given a target extension, bring its first element forward to the first position. All elements it passes are incomparable with it, since their order differs between the two extensions. Fix that position and repeat on the remaining suffix.

Auxiliary elements also leave the projected family connected. More precisely, deleting them yields exactly the extensions of the induced partial order on the cells. For the nontrivial inclusion, take a linear extension of the cell suborder and insert all its comparisons into the full order relation before topologically sorting. A cycle would project to a cyclic sequence of cell comparisons: each segment through auxiliaries already implies a comparison in the induced suborder. All these comparisons follow the chosen cell order, which excludes a cycle. Topological sorting now extends the chosen cell order.

Consequently every term of an exact union lies in one valid-swap component. Conversely each component is represented by a single partial order. Keep the rank order between its successive singletons and adjacent swappable pairs, leaving only the members of such a pair incomparable. Its extensions are precisely that component.

The same lower bound applies to a disjunction of conjunctions of pairwise rank comparisons, even when the candidate is promised to be a total order. On distinct named cells the negation of one comparison is its reverse. A satisfiable conjunction therefore describes the extensions of its transitive closure. In contrast, checking a single candidate order uses a conjunction of the hinge directions and the clauses excluding same-page alternations.

## An explicit exponential family

Start with eight cells in one row, numbered from zero. Prescribe the seven rank directions along the row as `+++--++`, with $+$ meaning the cell on the left is below the one on the right. The following four orders satisfy the signs.

| Choice | Cell order |
| --- | --- |
| 0 | 0 1 2 5 4 3 6 7 |
| 1 | 0 1 2 5 6 7 4 3 |
| 2 | 0 5 4 1 2 3 6 7 |
| 3 | 0 5 6 7 4 1 2 3 |

Directly in each row of the table, no pair of hinges with the same index parity alternates. The rank of cell 0 precedes that of cell 7, and neither rank is strictly inside any odd-index hinge interval. Place $t$ such blocks consecutively along the strip. Point each joining hinge from the earlier block into the later block and concatenate the independently chosen orders. The new hinges are all on the odd-index page. The exposed end ranks prevent a private hinge from crossing a join. Two successive joins are disjoint because the first end rank of their shared block precedes its last. This yields $4^t$ different orders for one labeled row.

For a chosen row order $S$, place row $A$ in order $S$, row $B$ in reverse order, and row $C$ in order $S$, using three successive intervals of ranks. Give rows $A,C$ the prescribed longitudinal directions and row $B$ their reversals. Point every transverse hinge from $A$ to $B$ or from $B$ to $C$. On each transverse page all hinges nest, since the two row orders at their ends are reverses. Longitudinal hinges in distinct rows have disjoint rank intervals. Thus the same set of directed hinges realizes all $4^t$ distinct three-row orders. Converting hinge directions into MV labels using checkerboard parity fixes one ordinary input independently of $S$. Its width is even, so every one of these orders needs a separate poset term.

The [generator and checker](poset_blocks.py) emits the full MV input and a chosen stack. Run `python3 poset_blocks.py --check` for all choices through width 24. The table and concatenation argument give the bound at every width $8t$.

The [Lean proof](lean/MatchingRigidity.lean) checks the directed-matching swap obstruction, its implication for two linear extensions on named elements, the even-column pairing identity, and the four exposed eight-cell row orders. The odd-width classification, auxiliary-element projection and concatenation for arbitrary $t$ are written arguments.
