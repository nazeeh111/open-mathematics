# A betweenness test on three cells

A fixed mountain–valley assignment on a $3\times5$ grid can test betweenness of three distinguished cells in one outer row. It has valid stacks with either endpoint order, and every valid stack puts the designated middle terminal between the other two.

Name the rows $A,B,C$ from top to bottom and the columns $0,\ldots,4$ from left to right. Specify layer comparisons using $+$ when the cell on the left of an along-row crease, or above a between-row crease in the unfolded grid, is below its neighbor in the folded stack. Use $-$ for the opposite comparison. Since neighboring cells have opposite face normals, these signs determine a unique mountain–valley assignment once the initial face orientation is fixed.

| Crease sequence | Comparison signs |
| --- | --- |
| Along row $A$ | `-+-+` |
| Along row $B$ | `-+-+` |
| Along row $C$ | `-+++` |
| Between $A$ and $B$ | `-+-+-` |
| Between $B$ and $C$ | `+-++-` |

The terminals are $A_0,A_2,A_4$. There are exactly three valid stacks, listed from bottom to top.

~~~text
A1 A3 B3 C1 B1 B0 C0 B2 C2 C3 C4 B4 A4 A2 A0
A3 B3 A1 C1 B1 B0 C0 A0 B2 C2 C3 C4 A2 B4 A4
A3 B3 C1 A1 B1 B0 A0 C0 B2 A2 C2 C3 C4 B4 A4
~~~

The [checker](betweenness.py) exhausts the possible layer orders by placing cells from bottom to top. An eligible cell must have all its required predecessors placed and must close the most recently opened crease on each side where its partner is already placed. On a given side, two crease intervals with alternating endpoints produce a closure out of order. Conversely, closing any still-open interval out of order produces an alternation with the more recently opened interval. Thus this rule checks exactly the side constraints of the static model, and the exhaustive search certifies that the displayed terminal relation holds over all folds. [Morgan, *Map Folding*, §1.1.3](https://erikdemaine.org/theses/tmorgan.pdf#page=10)

## Joining two tests

Use the original gadget in columns 0–4 and rotate a second copy by 180 degrees in the paper plane in columns 5–9. Rotation takes each local terminal $A_j$ to global $C_{9-j}$. Prescribe the three join creases between columns 4 and 5 to have the rightward comparison signs `+++`, or prescribe all three to have signs `---`. The corresponding mountain–valley markings on the join alternate by row.

For either of these fixed joins, all four pairs of terminal orders extend to valid full stacks. The checker tries the three possible orders in each block and enumerates their interleavings, including the three joining creases in the noncrossing checks. Every full stack restricts to one of the three valid orders of each block, so the enumeration also certifies that neither block acquires other projected terminal orders. If the second copy is placed without rotation, no choice of the three join comparisons preserves all four pairs.

This composition permits two disjoint tests and preserves the choices independently. A reduction from Betweenness would need shared variable orders: an occurrence in one test would have to agree with occurrences of the same variable in other tests. The two-block composition imposes no such agreement.

## Limitation of copying via physical paths

In Akitaya et al.'s upward book-embedding reduction, disjoint variable paths link the terminal copies, and each order-preserving tree has a connected internal part adjacent to every variable path. Contracting each variable path and each internal tree gives a complete bipartite minor, one side for variables and the other for the trees. With at least three on each side this contains $K_{3,3}$. Thus a direct realization of that routing architecture by physical crease paths would require a nonplanar minor in the planar grid. A grid reduction would need another copy mechanism, such as one carried by constraints on the layer order. [Akitaya et al., *Upward Partitioned Book Embeddings*, §§3.1–3.2 and 4.1](https://arxiv.org/html/1708.06730)

Run `python3 betweenness.py` in this directory to reproduce the two enumerations.
