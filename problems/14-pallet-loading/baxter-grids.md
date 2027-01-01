# How many grids does an optimal pallet need?

[Read the paper](baxter-grids.pdf) · [LaTeX](baxter-grids.tex) · [Source archive](baxter-grids-arxiv.tar.gz)

A 66 by 70 board holds 32 tiles of size 9 by 16, and **ten grids are necessary and sufficient**. A grid is a rectangular array of abutting tiles in one orientation. The lower bound holds for every optimum, even for rectangle partitions that may cut across tiles.

The family in Theorem 1.1 has waste $Kst$ and minimum grid count $3K+1$. At equality the gaps are exactly $K$ rectangles of size $s$ by $t$. The two wall lengths can have arbitrary extra multiples of the tile area. As functions of those two period counts, both the number of layouts admitting a minimum partition and the number of such partitions are polynomials of degree $K$ in each variable.

This gives a lower bound on explicit lists. The indexed construction below stays short even when listing every grid would require exponential space. The result leaves unrestricted [TOPP 55](https://topp.openproblem.net/p55) open.

## Read a tile without expanding the grids

Run these examples from the problem directory with Python 3.10 or later. All the modules use the standard library.

```sh
python3 -B baxter_grids.py 66 70 9 16 --tile 31
python3 -B baxter_grids.py 66 70 9 16 --grid 9
python3 -B baxter_grids.py 66 70 9 16 --vacancy 0
python3 -B baxter_grids.py 66 70 9 16 --cell 65 69
```

The four positional inputs are the board width and height followed by the shorter and longer tile sides. Coordinates start at the lower left. Tile, grid, gap and cell numbering starts at zero. The example's last tile starts at $(57,54)$ with size $9$ by $16$. The first gap starts at $(16,16)$ with size $2$ by $2$. Cell $(65,69)$ is in grid 9 and tile 31. A query in a gap returns a null location. Very large input integers can use the prefix `0x`. The JSON reader prints integers longer than 2,000 bits as hexadecimal strings.

```python
from baxter_grids import Plan

S = Plan.from_board(66, 70, 9, 16)
assert (S.K, S.s, S.t, S.n, S.count) == (3, 2, 2, 32, 10)
assert S.grid(9) == (48, 54, 18, 16, 9, 16)
assert S.tile(31) == (57, 54, 9, 16)
assert S.vacancy(0) == (16, 16, 2, 2)
assert S.locate(16, 16) is None
assert S.locate(65, 69) == (9, 31)
assert S.sharp and S.primitive

k = 1 << 4096
B = Plan(3*k + 1, 4*k + 1, k - 1, J=k, L=k)
assert B.count.bit_length() == 4098
assert B.n.bit_length() == 16388
x, y, w, h = B.tile(B.n - 1)
assert B.locate(x+w-1, y+h-1) == (B.count - 1, B.n - 1)
assert not B.sharp
```

A grid record gives the lower left corner, total width and height, and tile width and height. The plan's `sharp` flag says whether the unrounded row and column relaxation attains the exact optimum. The `primitive` flag concerns the greatest common divisors of the two price pairs in Section 7.

## Which boards are included?

Use coprime $3\le a<b$, positive $K,s,t$ with $Ks+t<a$ and $s+Kt<b$, and nonnegative $J,L$. Write $P=ab$. The unique $C,D$ between zero and $P$ satisfy

$$b\mid C,\qquad a\mid C+s,\qquad a\mid D,\qquad b\mid D-t.$$

The walls are $W=(K+1)C+s+JP$ and $H=(K+1)D-t+LP$.
The default gap has $s=t=1$. Use `Plan(a,b,K,J,L,s,t)` to construct such a board or `Plan.from_board(W,H,a,b)` to recognize it. A failed family test raises `ValueError` and gives no decision about other inputs.

## Choose a permutation

Theorem 5.1 describes the layouts whose two sequences of gap coordinates occur in increasing subscript order. The permutations satisfy the Baxter dividing-line condition. Use zero-based values from the bottom row upwards. Each optional sequence of extra periods has length $K+1$. The output contains a minimum partition for the selected permutation and the staircase data of Theorem 6.2.

```python
from math import comb, prod
from baxter_grids import realize

layout = realize(9, 16, [1, 3, 2, 0], s=2, t=2)
assert len(layout.arrays) == 10
assert sum(g.n for g in layout.arrays) == 32
steps = [len(component.strips) for component in layout.stairs]
assert sum(steps) == 6
choices = prod(comb(2*d, d) // (d+1) for d in steps)
assert choices > 0
```

The `arrays` field describes this particular arrangement. The associated `plan` stores dimensions and counts, and its indexed methods always give the canonical increasing permutation.

## Count all minimum partitions

The finite search in Section 4 is exponential in $K$. It has no loop over the numerical period counts. The `pattern_counts` table may be reused for any input with the same $K$. Hole indices in this table start at one as in Section 4.

```python
from baxter_grids import Plan
from baxter_orders import counts, pattern_counts, polynomial

S = Plan.from_board(66, 70, 9, 16)
T = pattern_counts(3)
assert counts(S, T) == (22, 108)
assert polynomial(S, T) == {(0, 0): (22, 108)}
```

For the nonmonotone example in Figure 3, run `python3 -B baxter_orders.py`. The final line reports 192 minimum-grid layouts and 1,456 minimum partitions for the 176 by 179 pallet. The first component of each pair of counts distinguishes different physical layouts of unlabelled tiles. The second counts all minimum grid partitions, including several partitions of the same layout.

## Reproduce the checks

```sh
python3 -B audit_baxter_grids.py
python3 -B audit_baxter_sampling.py
python3 -B audit_baxter_orders.py
```

* The first script checks 2,824 indexed boards and 123,705 tile positions. It also compares the price criterion to exact convex hull calculations on 700 boards, tests all permutations of sizes two through seven against the forbidden patterns, and enumerates the physical optima of ten small boards. Seven exact-cover runs allow every possible vacancy position. Three larger runs use the two necessary residue tables to prune the positions.
* The second script uses row partitions to compute a minimum rectangle count on 365 small vacancy patterns. It checks the equality test without using the planar counting argument.
* The third script independently minimizes rectangle counts on the four color classes of each of 2,618 Baxter permutations. It checks the full coefficient tables through $K=4$, lifts 3,422 partition records, and compares distinct physical layouts by their oriented corner sums. This is the longest of the three checks.

The finite replays complement the proofs. The counting algorithm is unnecessary for the indexed decoder.
