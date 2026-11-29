# Unbounded switches when both strip orders are fixed

Write $A_j,B_j,C_j$ for the top, middle, and bottom cells in column $j$, with columns indexed from zero. A middle-row gap is an interval of the layer order between consecutive $B$ cells, before the first $B$ cell, or after the last $B$ cell. A switch in a gap is an adjacent change between rows $A$ and $C$. Consider the problem of merging two prescribed layer orders on the $AB$ and $BC$ strips. Even when a merge exists, no constant bound on the number of switches per gap suffices.

In the static model, crease pairs between columns $j,j+1$ share a side according to the parity of $j$. Each family of creases between consecutive rows has its own side. On each side, the crease endpoint intervals must be nested or disjoint. The construction below gives one valid stack, so its relative orders on neighboring cells determine a realizable mountain–valley assignment. [Morgan, *Map Folding*, §1.1.3](https://erikdemaine.org/theses/tmorgan.pdf#page=10)

## Constructing a merge

Take the following width-five block, listed from bottom to top in two parts.

~~~text
P = A0 C0 B0 A2 A3 B3 B2 B1 B4 A4 C4
Q = C1 C2 C3 A1
~~~

In $PQ$, the crease intervals on the four sides, in zero-based layer ranks, are as follows.

| Crease family | Endpoint intervals |
| --- | --- |
| Even column boundary | $[0,14],[1,11],[2,7],[3,4],[5,6],[12,13]$ |
| Odd column boundary | $[3,14],[4,9],[5,8],[6,7],[10,13],[11,12]$ |
| Between $A$ and $B$ | $[0,2],[3,6],[4,5],[7,14],[8,9]$ |
| Between $B$ and $C$ | $[1,2],[5,13],[6,12],[7,11],[8,10]$ |

Take $k$ such blocks of columns, numbered $i=0,\ldots,k-1$. In block $i$, add $5i$ to each column number. Interchange $A$ and $C$ when $i$ is odd. Denote the resulting sequences by $P_i,Q_i$, and combine them in this order.

~~~text
P0 P1 ... P{k-1} Q{k-1} ... Q1 Q0
~~~

Each block retains its own internal order. Across distinct blocks, an interval joining a prefix to its suffix contains the whole of every later block. An interval wholly in the prefix or suffix has no layer of any other block between its endpoints. These two facts ensure that any pair of creases internal to different blocks is nested or disjoint.

The crease across each block boundary joins corresponding rows in two consecutive triplets at the end of one prefix and the start of the next. Their row orders are reversals. At an even-to-odd boundary they are $(B,A,C)$ and $(C,A,B)$, and at an odd-to-even boundary they are $(B,C,A)$ and $(A,C,B)$. Thus the three intervals across the boundary nest. Intervals from different boundaries are disjoint. The only cells inside a boundary interval belong to the same two triplets, whose creases toward their own block lie on the other column side. Row-to-row creases use separate sides. No crease internal to a block can therefore alternate with a boundary crease. The combined stack is valid.

Define the prescribed $AB$ and $BC$ strip orders by restricting this combined stack to the two indicated rows. Thus the stack itself witnesses the feasibility of the merge.

## Forcing switches in every merge of those orders

For each even-indexed block $i$, select the crease $A_{5i+2}A_{5i+1}$ and the crease $C_{5i+4}C_{5i+3}$. Omit the $C$ crease if this is the final block. All selected creases meet the odd column side. Their first endpoints in the constructed stack precede the last middle-row cell, and their second endpoints lie in the final middle-row gap.

The opening endpoints must have the same order in every merge of the prescribed projections. Within block $i$, $B_{5i+3}$ separates $A_{5i+2}$ from $C_{5i+4}$. Between successive even-indexed blocks $i$ and $i+2$, $B_{5(i+1)}$ separates the opening of the selected $C$ crease in block $i$ from the opening of the selected $A$ crease in block $i+2$. Each separator is visible in both projections. Every opening endpoint remains below the final $B$ cell and every closing endpoint remains above it, because these comparisons lie in the prescribed projections.

Since all selected creases lie on the same side, their closing endpoints must occur in the reverse of the forced opening order. Two openings followed by their closings in the same order would alternate. The sequence of opening endpoints alternates by row. Each even-indexed block contributes two endpoints, except when the final block is even-indexed, in which case it contributes one. There are exactly $k$ selected creases, so their closing endpoints form an alternating subsequence of length $k$ in the final gap. That gap therefore has at least $k-1$ switches, regardless of the other cells there.

This lower bound holds for the specified pair of strip orders. In the original decision problem only the mountain–valley labels are prescribed, so an algorithm may choose different strip orders. The construction gives no switch lower bound over all folds of those labels.

Run `python3 gap_switches.py` to check the full stack and the order-forcing comparisons at several widths. Additional copy counts can be supplied as arguments.
