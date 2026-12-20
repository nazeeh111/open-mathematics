# Set disjointness across the two strips of a map

For each pair of binary vectors $x,y$ of length $k\ge1$, construct a fully labeled $3\times 6k$ grid. Its middle-row hinges all point in increasing column order. Its upper strip depends only on $x$, its lower strip only on $y$, and every input hinge in the overlap has a fixed label. Then
$$
  \text{a static flat folding exists}\quad\Longleftrightarrow\quad
  \forall i,\ x_i y_i=0 .
$$
In particular the *unique* middle-row order on every input is known in advance. Even with this promise, the two strips can convey linearly many independent conflicts. This is a lower bound on communication between separately held strips. Reading all the bits of the constructed family gives a linear-time test.

## The six-column block

Number cells in row-major order starting with zero. Specify a two-row strip's hinge directions by pointing every hinge from earlier to later in one of the lists below. The lists prescribe only the labels. A different total order respecting the same labels is allowed. The lower strip uses the same numbering after reflecting it vertically, so local IDs 0 through 5 denote the bottom row. Convert directions to physical labels using the parity of the actual cell in the three-row grid, as in the [layer-order model](README.md#the-layer-order-model).

| Strip and input | Order encoding its hinge directions |
|---|---|
| Upper, 0 or lower, 1 | 0 6 7 1 2 8 9 10 11 5 4 3 |
| Upper, 1 | 2 1 0 6 7 8 9 3 4 10 11 5 |
| Lower, 0 | 0 6 7 1 2 8 9 3 4 10 11 5 |

The shared middle cells occur in order 6 through 11 throughout. For the three allowed inputs the following full orders realize the corresponding assignments, from bottom to top.

| Inputs | Full stack |
|---|---|
| 00 | 0 12 6 7 13 1 2 14 8 9 15 16 10 11 17 5 4 3 |
| 01 | 0 12 6 7 13 1 2 14 8 9 10 11 17 5 4 16 15 3 |
| 10 | 2 1 0 12 6 7 13 14 8 9 15 3 4 16 10 11 17 5 |

For input 11, the labels force the directed path
$$2<1<7<13<14<8<9<3<4<10<16<15.$$
Consequently the hinge from 2 to 3 alternates with the hinge from 14 to 15. Both cross the boundary between columns 2 and 3 in the unfolded sheet and lie on the same side of the folded square. This excludes *every* stack for those labels.

## Repeating blocks

Place the blocks side by side in physical order and direct all three joining hinges forward at each boundary. A conflict within one block persists on the whole sheet by restriction. For disjoint inputs concatenate the three-row witnesses in block order. Width six is even, so the two longitudinal pages agree between all translated blocks. Every join uses the odd page.

In each listed witness the end cells occur in the order $0,12,6,11,17,5$. No end cell is strictly inside an odd-page private hinge interval, as one checks directly in the three lists. The three hinges of one join are nested because the row order reverses between consecutive end triples. Joins on either side of a common block are disjoint because all its left ports precede all its right ports. More distant joins are disjoint by block order. A private hinge can cross a join only by enclosing its incident end cell on the same page. This proves validity of the full stack. Each strip separately always has a fold, for it is the restriction of the full witness with the opposite vector set to zero.

## What summaries of the strips must retain

Consider protocols where one party holds each strip, with the middle labels public. The induced yes/no matrix contains the disjointness matrix of dimension $2^k$ on each side. Its $2^k$ accepting inputs $(x,\bar x)$ lie in distinct all-accepting rectangles: for $x\ne x'$, some coordinate differs and at least one of $(x,\bar x')$, $(x',\bar x)$ intersects there. Hence at least $2^k$ accepting rectangles are necessary, and deterministic protocols require at least $k$ bits in the worst case. In particular an independently computed deterministic upper-strip summary used for *all* partners needs at least $2^k$ distinct values. Bounded-error randomized protocols also require $\Omega(k)$ communicated bits by the disjointness lower bound. This applies across the rows even though the middle cells have a fixed physical order. The [earlier streaming construction](streaming.md) divides inputs at a column boundary. [Razborov’s distributional lower bound](https://people.cs.uchicago.edu/~razborov/files/dis.pdf)

## Reproduction and formal scope

Run `python3 row_disjointness.py` from the problem folder. The checker constructs the physical labels, checks the three stacks and their exposure, verifies the directed crossing obstruction, and tests all 84 vector pairs of lengths one through three. [Generator and checks](row_disjointness.py)

Lean 4.19 proves the exact six-column truth table for existential valid stack orders in the repository model. It verifies the positive ranks with the established rank checker and derives the forced crossing directly from the prescribed creases. The arbitrary-width composition and communication lower bounds have written proofs. [Lean theorem](lean/RowDisjointness.lean)

Nazeeh Abdul-Hadi directed the investigation and specified its source model and verification requirements. OpenAI Codex found the blocks by search, developed the composition argument, and wrote the program, Lean proof and research note. The later [three-row preprint](grid-hardness.pdf) proves NP-completeness for unrestricted recognition with only the crease labels supplied. [Eppstein’s explicit three-row question](https://ics.uci.edu/~eppstein/pubs/ACM-UCI-2026.pdf#page=10)
