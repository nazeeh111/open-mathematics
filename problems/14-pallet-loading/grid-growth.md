# The sharp additive loss of four grids

Four rectangular grids suffice to come within $2a-3$ tiles of the unrestricted maximum. This holds for coprime tile sides $2\le a<b$ and board sides $W,H\ge2ab$. The guarantee requires a single modular inverse and two layouts. The [paper](grid-growth.pdf) proves the bound and its sharpness. Its appendix proves the corner reduction from [Four homogeneous grids in pallet loading](corner-grids.pdf). The [source](grid-growth.tex) is also available in a [one-file archive](grid-growth-arxiv.tar.gz).

For $b=3a^2+1$, $W=Pab-a-b$ and $H=Qab-a-b$, the difference between the area floor and the best four grids is

$$
\min\{2a-3,\ \min(P,Q)+a-3\} \quad(P,Q\ge3).
$$

For $P,Q\ge4$ the construction with eleven grids reaches the area floor. In particular the $305\times305$ board holds 1107 tiles of size $3\times28$. Four grids can hold at most 1104.

## Checking a layout

The [construction and reader](grid_growth.py) use the board and original tile lengths in the order $W,H,a,b$. A record gives the lower-left coordinates, the oriented tile width and height, and the numbers of columns and rows. The reader checks every pair of grid rectangles for separation and returns the actual tile count. Invalid data raise `ValueError`.

~~~python
from grid_growth import board, eleven, four, guarantee, read
from corner_grids import solve

fields = board(3, 4, 4)
assert fields == (305, 305, 3, 28)
upper, layout = guarantee(*fields)
assert upper == 1107
assert read(*fields, layout.grids) == layout.count == 1104
best = four(3, 4, 4)
assert best.count == solve(*fields)[0] == 1104
full = eleven(3, 4, 4)
assert read(*fields, full.grids, 11) == full.count == 1107

fields = board(8, 4, 9)
upper, layout = guarantee(*fields)
assert (layout.count, four(8, 4, 9).count, upper) == (52984, 52988, 52997)
~~~

The second board illustrates the distinction between the two-layout guarantee and the optimum among all four-grid layouts. For general boards use [the exact four-grid solver](corner_grids.py). The paper proves that the deficit relative to the long-side bar bound is nondecreasing and concave along integer rays of wall increments by $ab$. Once $W\ge(2a-1)ab$ with $H\ge2ab$, each additional $ab$ of width adds exactly $H$ tiles to the four-grid maximum. The conclusion holds with the walls exchanged.

Run `python3 -B audit_grid_growth.py` from this directory. The [audit](audit_grid_growth.py) compares the two layouts and the existing solver with direct maximization of the full corner formula on 348 boards, checks 403 exact-family instances, expands 18 layouts into unit cells, and checks 80 sequences of board extensions. These are finite checks. The mathematical results have written proofs. The four-grid restriction counts final filled grids and allows no further subdivision within each grid. The general [TOPP 55](https://topp.openproblem.net/p55) question remains open.

Nazeeh Abdul-Hadi chose the problem and directed the investigation, verification and presentation. OpenAI Codex developed the arguments, software, text and figures.
