# Page-compression obstructions

A three-row static map can fold and still require more than two upward-book pages, even if every hinge may be assigned a new page independently. A second example requires all four pages when compression is restricted to merging whole natural pages.

The natural pages are the even and odd column-boundary creases, $H_0$ and $H_1$, and the two row seams, $V_0$ and $V_1$. Cells are named $A_j,B_j,C_j$ from upper row to lower row, starting at column zero. Each listed layer order runs from bottom to top and defines the direction of every hinge from its earlier cell to its later cell. With the initial face orientation fixed, those directions determine the mountain–valley labels.

## A fold that has no two-page redraw

Use the following stack on the $3\times3$ grid.

~~~text
C0 A0 B0 C2 A2 B2 B1 A1 C1
~~~

The column blocks occur in order $0,2,1$. The row order in columns 0 and 2 is the reverse of the row order in column 1. Therefore the three hinges at each column boundary nest. The two column boundaries lie on different pages. Row-seam hinges from distinct columns lie in disjoint layer blocks. Hence the stack is a valid fold.

The underlying grid consists of its eight-vertex rim cycle and four spokes from $B_1$ to $A_1,B_2,C_1,B_0$. In any planar embedding of this graph, the rim separates the plane into two regions. The center and the interiors of its spokes lie in one region, so the cyclic order of the spokes at the center follows the order of their endpoints on the rim, up to reversal. In the directed grid, the two horizontal spokes enter $B_1$, and the two vertical spokes leave it. Their directions alternate in this forced cyclic order.

In an upward planar drawing, the incoming edges at any vertex form one consecutive group in the cyclic order, and the outgoing edges form another. This is because their incident portions approach from below and leave above, respectively. Consequently the directed grid is not upward planar. Any upward two-page book embedding would supply an upward planar drawing by drawing the two pages on opposite sides of a vertical spine. Thus no topological order and no assignment of individual hinges to two pages can work. The checker independently tests every one of the 160 topological orders and verifies that its alternating-edge graph is not bipartite. [Da Lozzo, Frati, and Rutter, *Upward Book Embeddings of Partitioned Digraphs*, §1](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SoCG.2026.36)

## A fold for which every merger of natural pages fails

Use the following stack on the $3\times9$ grid.

~~~text
A2 A1 A0 B0 C0 C1 B1 B2 C2 C3 C4 C5 B5 B4 B3 A3 A4 A5 A6 B6 B7 A7 A8 B8 C8 C7 C6
~~~

Every consecutive pair in the stack is a grid hinge. Its directions therefore force this entire topological order. The hinge intervals, in zero-based stack ranks, are as follows.

| Page | Hinge intervals |
| --- | --- |
| $H_0$ | $[0,15], [1,2], [3,6], [4,5], [7,14], [8,9], [10,11], [12,13], [16,17], [18,21], [19,20], [25,26]$ |
| $H_1$ | $[0,1], [5,8], [6,7], [9,10], [11,26], [12,19], [13,14], [15,16], [17,18], [20,23], [21,22], [24,25]$ |
| $V_0$ | $[0,7], [1,6], [2,3], [12,17], [13,16], [14,15], [18,19], [20,21], [22,23]$ |
| $V_1$ | $[3,4], [5,6], [7,8], [9,14], [10,13], [11,12], [19,26], [20,25], [23,24]$ |

On each original page the listed intervals are nested or disjoint, so the stack is valid. Each pair of pages has alternating intervals and cannot share a single page.

| Pages merged | Alternating intervals |
| --- | --- |
| $H_0,H_1$ | $[7,14], [11,26]$ |
| $H_0,V_0$ | $[7,14], [12,17]$ |
| $H_0,V_1$ | $[18,21], [20,25]$ |
| $H_1,V_0$ | $[5,8], [0,7]$ |
| $H_1,V_1$ | $[11,26], [10,13]$ |
| $V_0,V_1$ | $[12,17], [10,13]$ |

Thus even choosing which natural pages to merge separately for each input cannot compress this fold to three pages. This second example concerns merging whole pages.

## Scope of the two-page algorithm

The cubic variable-embedding algorithm of Da Lozzo, Frati, and Rutter applies to two prescribed pages on a biconnected directed partial 2-tree. The $3\times3$ grid already has a $K_4$ minor, with connected branch sets $\{A_0,A_1,A_2\}$, $\{B_2,C_2,C_1\}$, $\{C_0,B_0\}$, and $\{B_1\}$. Every three-row grid of width at least three contains that subgrid. The paper's fixed-embedding algorithm also requires a two-page partition. The small fold above rules out obtaining one in general by reassigning the existing hinges. [Da Lozzo, Frati, and Rutter, §§3, 5–6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol367-socg2026/LIPIcs.SoCG.2026.36/LIPIcs.SoCG.2026.36.pdf)

Run `python3 page_compression.py` for the checks.
