# A positive fractional packing can exceed the integer optimum

For $k\ge0$, put $M=32+20k$. On a $22\times M$ pallet with $4\times5$ tiles, the maximum number of disjoint tiles is $34+22k$. The placement LP on the integer grid has optimum $35+22k$. Moreover, every LP solution of that optimal weight has some unit cell with coverage strictly between zero and one.

The LP places nonnegative weights on legal tile placements, limits the total weight covering each unit cell to one, and maximizes the total placement weight. A fractional cover of an integral mask would give weight exactly one on the designated region and zero elsewhere. This extra requirement matters even when the optimum LP objective is an integer. Letchford and Amaral reported the seed instance in their numerical study. Below are exact witnesses, a proof for all $k$, and an independent finite-state replay. [Letchford and Amaral](https://doi.org/10.1016/S0377-2217(00)00163-6)

## Attainment and the LP bound

A $22\times20$ strip tiles using three columns of width 4 and two columns of width 5, giving 22 tiles. Combine one such strip with a $20\times12$ grid of 12 tiles to get 34 tiles in the seed. Appending $k$ strips attains the stated integer lower bound.

For the fractional seed, use transposed coordinates on $32\times22$. For each lower-left anchor in the table, include all its distinct reflections in the two pallet axes at the indicated weight. The sets of horizontal and vertical coordinates in a row specify a Cartesian product.

| Tile size | Horizontal anchors | Vertical anchors | Weight |
| --- | --- | --- | --- |
| $4\times5$ | $10,12,14$ | $4,8$ | $1/4$ |
| $5\times4$ | $10,12$ | $4$ | $1/4$ |
| $4\times5$ | $0,4,8$ | $0,5$ | $1/2$ |
| $5\times4$ | $0,5,10,12$ | $0$ | $1/2$ |
| $5\times4$ | $0,5$ | $4,8$ | $1/2$ |

The resulting seed has total weight 35. The eight cells at $\{10,11,20,21\}\times\{10,11\}$ are half covered, and every other cell is covered exactly once. These finite sums use quarter units in the [verifier](fractional.py). Append ordinary $22\times20$ strips as above.

Color cells by $(x+y)\bmod5$. Each tile contains four cells of each color. The seed contains 140 cells of color 4: the full blocks of five rows or columns have balanced colors, and the remaining $2\times2$ corner has no cell of color 4. Each added strip contains 88 cells of that color. Thus four times the LP objective is at most $140+88k$, proving optimality.

## The weightmap question in the updated TOPP entry

[Friedrich’s final discussion](https://drops.dagstuhl.de/storage/00lipics/lipics-vol366-fun2026/html/LIPIcs.FUN.2026.18/LIPIcs.FUN.2026.18.html) asks whether the best nonnegative weightmap can exceed the integer optimum by at least one. The [16 December 2026 TOPP revision](https://topp.openproblem.net/p55) records the question. This family gives a difference of exactly one.

Give each cell of color 4 weight $1/4$ and every other cell weight zero. Every permitted integer placement has weight one, and the total is $35+22k$. Conversely, multiply each placement inequality of any feasible weightmap by the corresponding fractional placement weight above and sum. At each cell the coefficient on its nonnegative weight is at most one. Thus the weightmap total is at least $35+22k$. The ordinary optimum is $34+22k$ by the construction and exclusion in this note.

[Letchford and Amaral, pp. 591–592](https://doi.org/10.1016/S0377-2217(00)00163-6) already list the $32\times22$ instance and the integer optimum 34, and discuss a possible bound of **at most** one. The example reaches that value. It answers the strict inequality question about this relaxation and leaves the five-integer NP question open.

## Why the four unused cells cannot be whole

Suppose a fractional solution at this objective had only zero or one cell coverages. It would leave exactly four unit cells vacant. All positive-weight placements avoid those cells. The residue-table calculation in the [separated-vacancy proof](separated-vacancies.md#a-residue-constraint-on-every-integer-packing) applies with **real** additive row and column contributions: each placement has a side equal to the modulus 5. The vacancy table itself has four integral units, hence an empty residue row and column. Since both pallet dimensions are 2 modulo 5, its support must be the $2\times2$ product of high residues; the low-residue product would require nine vacancies. Each of residual row classes 0 and 1 therefore contains exactly two vacancies.

In physical row $y$ let $P_y$ and $Q_y$ be the total weights of width-4 and width-5 tiles meeting the row, respectively. The following elementary fact lets us use integer line partitions even for fractional weights. In a run of completely covered cells, a width interval $[i,j)$ of weight $w$ gives an edge of flow $w$ from $i$ to $j$. The difference of adjacent unit cell loads gives flow conservation at internal vertices; the run has unit flow from left to right. Every such flow is a convex combination of directed paths by successively subtracting the minimum weight on a positive path. Each path is a tiling of the run. Taking products of choices for multiple runs shows $(P_y,Q_y)$ is in the convex hull of integer width counts for the row.

If the row has $e_y$ vacancies, those integer width counts satisfy $4P+5Q=22-e_y$. The residue argument gives $e_y\in\{0,1,2\}$. For zero vacancies the only pair is $(3,2)$, and for one vacancy it is $(4,1)$. For two vacancies the possible pairs are $(5,0)$ and $(0,4)$. Consequently

$$
P_y=3+e_y-5z_y,\qquad Q_y=2-e_y+4z_y,
$$

where $z_y=0$ for $e_y<2$ and $0\le z_y\le1$ for $e_y=2$.

A width-4 tile has height five, so the sum of $P_y$ over a row residue modulo 5 is independent of that residue. In classes 0 and 1 there is one more physical row than in each other class, and each has two vacancies. Relative to a low class this gives an excess of $3+2=5$ before subtracting $5\sum z_y$. It follows that $\sum z_y=1$ in **each** high class. Since there are only two vacancies in each, they must occur on one physical row with $e_y=2$ and $z_y=1$. There are precisely two such rows in all. They have $Q_y=4$ and every other row has $Q_y=2$.

Finally each width-5 tile has height four. The sums of $Q_y$ over the four row residues modulo 4 must therefore be equal. The number of physical rows is the same in each class because $4\mid M$. Relative to the uniform baseline of 2, the two exceptional rows contribute four extra units in total. Equal class totals require one extra unit per class, while each exceptional row contributes two to a single class. This contradiction excludes an integral vacancy mask, including for an ordinary packing. The attained lower bound is consequently the integer optimum. Flooring placements as in the [entry report](README.md#discretization-and-the-explicit-witness) also excludes a larger real-coordinate integer packing.

## Independent replay and scope

A second verifier scans rows of width 22. Its state records occupied cells reserved by previous starts and the subset of the four allowed vacancy residues already used. At the first available cell it tries both tile anchors or the corresponding unused vacancy. This is complete because any tile covering the first available cell and starting earlier would meet a previously processed cell. After a row fills, discard that row. Tiles may extend beyond the provisional last row, so acceptance requires empty residual occupancy and all four vacancy bits. Exact enumeration gives the same set of 76 reachable states at row boundaries 32 and 52, with the accepting state absent. The transitions repeat modulo 5, so induction gives the same exclusion at every $M=32+20k$. Run `python3 -m unittest -v test_fractional` to check the full sets and rational witnesses. [Tests](test_fractional.py)

The family rules out certifying a YES answer from a positive fractional placement of total weight $n$. It does not rule out a different criterion that also demands an integral mask and permits moving the holes when constructing a packing. A stronger lifting theorem that requires tiling the *specified* mask for every positive fractional exact cover would imply P = NP: for an explicitly listed finite grid region and fixed horizontal and vertical bars of length 3, its fractional LP is polynomial in the region size, while tiling the specified region is NP-complete. This argument uses the supplied mask; the original pallet problem supplies only five numbers. [Beauquier, Nivat, Rémila and Robson](https://doi.org/10.1016/0925-7721(94)00015-N)
