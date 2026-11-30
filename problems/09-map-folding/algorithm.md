# A constructible subclass and an exponential family of stack orders

The $3\times n$ static problem asks for a bottom-to-top order of all $3n$ cells. Reflection across every crease maps all cell interiors onto one square. With the orientation of the first cell fixed, the mountain–valley data prescribe a comparison between each pair of neighboring cells. The normal alternates with checkerboard parity. Creases separating columns $j,j+1$ meet one of two opposite sides of the folded square according to the parity of $j$, and creases separating rows $i,i+1$ meet the two other sides according to the parity of $i$. A valid stack respects the prescribed comparisons and never alternates the endpoints of two crease pairs on the same side. This is Morgan's total-order model. [Morgan, *Map Folding*, §§1.1.1 and 1.1.3](https://erikdemaine.org/theses/tmorgan.pdf#page=8)

Morgan's $O(n^9)$ algorithm for two rows goes through a top-edge view, a ray diagram, and a hidden tree. The ray diagram takes advantage of having a single centerline shared by all columns. Three rows have two centerlines whose tunnels share the middle row, so applying the two-row algorithm to each separately only checks necessary conditions. The 2026 UCI slides still list $3\times n$ as open. [Morgan, §§1.2, 2 and 4](https://erikdemaine.org/theses/tmorgan.pdf#page=10), [Eppstein, *Computational Complexities of Folding*](https://ics.uci.edu/~eppstein/pubs/ACM-UCI-2026.pdf)

## Removing a boundary row or column

The [boundary padding lemma](hardness.md#adding-an-outer-row-preserves-the-answer) gives an exact reduction whenever either horizontal centerline has uniform mountain–valley markings. At a vertex on such a line, the 3:1 mountain–valley ratio forces opposite markings on the perpendicular creases. The adjacent rows have opposite face normals, so those two creases prescribe the same along-row comparison as required by the lemma. The remaining two-row restriction can be tested in $O(n^9)$ by Morgan’s algorithm.

Transposing the lemma gives an initial linear-time reduction for arbitrary three-row inputs. Once the local 3:1 check passes, repeatedly delete either end column if all three creases joining it to the next column have the same marking. Eligibility of a column boundary depends only on its original three labels, so it suffices to scan inwards from each end. The remaining interval is equivalent to the original input, and the deleted columns can be restored in reverse order to lift a witness. Stop if only two columns remain, or apply the row deletion test if a horizontal centerline in the remaining interval has become uniform. The family left after these reductions has both markings on each horizontal centerline and on each of the two end column boundaries.

## Column-contiguous folded states

Write $X_{i,j}$ for row $i$, column $j$. A column-contiguous stack has the three cells of every column consecutively in the total order. The following two conditions characterize the assignments admitting such a stack.

1. For every $j$, the three comparisons $X_{i,j}<X_{i,j+1}$ have the same truth value for all rows $i$.
2. For each adjacent row pair $i,i+1$, the truth value of $X_{i,j}<X_{i+1,j}$ alternates as $j$ increases.

For necessity, consecutive layers per column give the same comparison across all rows of a pair of columns. The three creases joining these columns lie on the same folded side. If two corresponding rows appeared in the same relative order within both blocks, their creases would alternate. The internal row permutations of adjacent column blocks must therefore be reversals. This proves the second condition.

For sufficiency, pick an order for the first block satisfying its two adjacent-row comparisons. These are directed edges of a path on three vertices, so they are acyclic. Reverse this order in alternate columns. To order the blocks, scan the columns in increasing input order. Insert each new column block immediately before or after its predecessor in the current order, as prescribed by the first condition. At insertion, the new block-level crease has consecutive endpoints, so it cannot alternate with any existing crease. The relative ordering of existing endpoints is preserved throughout subsequent insertions. After lifting to layers, the three creases at each boundary nest because the blocks have mutually reversed row orders. Boundaries on the same folded side have disjoint endpoints at the block level, so any disjoint or nested pair stays disjoint or nested after the lift. The creases within each column run to the other two folded sides, one per side per column. They cannot alternate between distinct column blocks. A linked list gives an $O(n)$ recognizer and construction for this subclass.

Equivalently, this class has identical mountain–valley markings down the three edges of each column boundary after adjusting the middle row for its opposite face normal. Its mountain–valley marking along either horizontal centerline is constant, since alternating comparisons cancel the alternating face normal. For assignments satisfying Maekawa’s condition at every vertex, either of the two tests implies the other. The two marks along one centerline through a vertex agree exactly when the two perpendicular marks differ, since exactly one or three of the four marks must be mountains. Thus within the locally valid inputs, uniform markings along both centerlines alone characterize the existence of a column-contiguous stack.

## One assignment with exponentially many middle-row orders

Let $n=7k$, and number the columns from zero. In each consecutive block of seven input columns impose the following comparison vector on consecutive column pairs, identical for all three rows.

$$
(+,-,-,+,+,+).
$$

Here $+$ means the column with the smaller input index is below its successor. Between blocks impose $+$. Give the first column row order $(1,2,3)$ and reverse it in alternate columns, using those orders to prescribe the comparisons of vertically adjacent cells. These comparisons uniquely determine a mountain–valley assignment once the starting face orientation is picked.

For a local block with indices $0,\ldots,6$, either of the following bottom-to-top orders realizes the same comparison vector.

$$
(0,3,2,1,4,5,6), \qquad (0,3,4,5,2,1,6).
$$

For a direct noncrossing check, the endpoint ranks of the even-indexed creases are ([0,3],[1,2],[4,5]) in the first order and ([0,5],[1,4],[2,3]) in the second order. The odd-indexed creases are ([2,3],[1,4],[5,6]) in the first order and ([4,5],[1,2],[3,6]) in the second order. All intervals of a given parity are disjoint or nested. The shift of parity for alternate blocks leaves the check unchanged.

Concatenate the chosen local orders in increasing block order. The boundary creases have consecutive endpoint ranks since each local order begins at its first input column and ends at its last. Lift each column to its three-cell block using the alternating internal order, as in the construction above. Each choice gives a valid folded state, and the permutation of its middle-row cells records every choice. Thus the number of distinct middle-row orders for one assignment is at least $2^{n/7}$ along these widths. In particular, an approach that explicitly lists every feasible middle-row order can take exponential time even on the column-contiguous subclass, whose existence problem is linear. This count leaves open whether a polynomial-size symbolic representation suffices for arbitrary inputs.

## A forced monotone middle row still permits noncanonical outer runs

Let $B_0<\cdots<B_4$. In each outer row record a minus when its cell is below the matching middle cell, and a plus when above. Consider signs `--+--` for $A$ and `+---+` for $C$. A candidate construction places each maximal minus run in the gap before its first middle partner, and each plus run in the gap after its last middle partner, in decreasing column order within a run. Where two runs meet in a gap, the outer cells closing their transverse hinges precede those opening theirs. This gives individually valid strip orders

~~~text
A1 A0 B0 B1 B2 A2 A4 A3 B3 B4
B0 C0 C3 C2 C1 B1 B2 B3 B4 C4
~~~

Their middle gaps force $A_1<C_3<A_2<C_4$. The odd-side hinges $(A_1,A_2)$ and $(C_3,C_4)$ therefore cross in every merge. Nevertheless the same local hinge directions admit the stack below. In particular, choosing a canonical outer-run placement can lose a fold even when the labels already determine the middle order.

~~~text
C3 A1 A0 C2 B0 C0 C1 B1 B2 A2 A4 A3 B3 B4 C4
~~~

Reproduce the comparison from the problem folder:

~~~python
from cut_merge import check_order, merge
from strip_join import hinges, signature
u = (1,0,5,6,7,2,4,3,8,9)
v = (5,10,13,12,11,6,7,8,9,14)
w = (13,1,0,12,5,10,11,6,7,2,4,3,8,9,14)
edges = list(hinges(3,5))
check_order(w,range(15),edges)
for local in (u,v):
    visible = [e for e in edges if e[0] in local and e[1] in local]
    assert signature(w,visible) == signature(local,visible)
assert merge(5,u,v) is None
~~~
