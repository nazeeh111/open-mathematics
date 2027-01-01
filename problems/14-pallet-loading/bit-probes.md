# Reading an exponentially long path label

[Illustrated paper](bit-probes.pdf) · [TeX](bit-probes.tex) · [Source archive](bit-probes-arxiv.tar.gz) · [Underlying plane graph](reading-transport.md) · [Paper index](PAPERS.md)

When a grid walk would cross a tile, go around the tile instead. Read the resulting right and up steps as two letters. Give both letters order three, so three consecutive right steps cancel, for example. On a particular family of 3 by 4 tilings, walking from the bottom left to one vacant cell, around it and back gives a reduced word of **442,721,857,769,029,238,789 syllables**. The reader returns that exact word using **730 shared instructions**.

The [example](probe_shells.py) also checks a layout with two 1,031-bit pallet dimensions. Its record has 173,754 bits. The number of syllables takes 1,029 bits to write. From that record the reader obtains a program of 11,290 instructions, checks selected symbols and looks up phases at large ranks.

## Run the example

Use Python 3.10 or newer and the standard library from this directory. The first command includes the 730-instruction case. The second adds the largest case.

~~~sh
python3 -B probe_shells.py
python3 -B probe_shells.py --large
~~~

Each instruction either gives a single power of one generator or concatenates two previous results. The size reported counts instructions reachable from the answer. It excludes intermediate calculations. The paper proves the packing by surrounding two prescribed gaps with successively larger rectangular frames. The word test alone cannot prove a packing exists.

## Look up a phase without reading its predecessors

The example has a vacant 1 by 1 square directly below a 1 by 2 hole. Let $q=6\cdot 2^m$. A column meets the lower hole at height $6q$. A tile's phase is the horizontal coordinate of its left edge modulo its width. Read the tiles from the bottom, keeping those of width three. Remove any three consecutive copies of a phase and repeat until stable. Here the resulting list has length $3q/2$. The last entry can be read directly.

~~~python
from probe_shells import shell_data
from transport_probes import Projection, loads

board, bits, loop = shell_data(64)
three, four = loads(board, bits)
node = three.query(loop)
assert three.r.length[node] == 442721857769029238789
assert len(three.r.ancestors([node])) == 730
x, y, _, _ = board.holes[0]
line = Projection(three, 1, x, 0, y)
assert line.count == 3 * board.q // 2
j = line.count - 1
assert line.phase(j) == (1 + 2 * (j // 3) + int(j % 3 != 0)) % 3
~~~

[The reader](transport_probes.py) accepts a board with coprime tile dimensions $2\le a<b$, integer tile positions and prescribed rectangular holes. Use `Board(W, H, a, b, holes)` with one tuple `(x, y, width, height)` per hole. The two systems returned by `loads` use the two respective tile dimensions as moduli. A query is a list of grid vertices, with successive points joined by axial runs. Endpoints must lie on the outer boundary or on hole perimeters. The two letters in a reduced word alternate. `system.r.letter(node, j)` gives the axis and nonzero power of syllable number `j`, counting from zero. Axis 0 is horizontal. Axis 1 is vertical.

`Projection(system, axis, index, start, end)` requires a maximal occupied interval $[\mathrm{start},\mathrm{end})$ on the chosen line. Axis 1 scans column `index` upwards. Axis 0 scans row `index` to the right. When the interval is shorter than $ab$, no deletion can occur and the reduced list gives the full list for that orientation. A pair of projections does not reveal how the two orientations interleave.

## Where is tile number $i$?

The [physical reader](probe_tiles.py) takes the original dimensions and a zero-based tile rank. It also answers the inverse question of which tile covers a given cell. The five-input `decide` function gives an exact decision on the shell family with any common tile scale and either orientation of the board. A `ValueError` means the dimensions fall outside this reader's domain.

~~~python
from probe_tiles import ShellPacking, decide

q = 6 << 1024
g = (1 << 4096) + 7
dims = ((12*q + 5)*g + g - 1, (12*q + 3)*g + g//2, 4*g, 3*g)
n = 12*q*q + 8*q + 1
assert decide(*dims, n)
assert not decide(*dims, n + 1)
packer = ShellPacking(*dims)
x, y, w, h = packer.tile(n // 2)
assert packer.covering(x + w - 1, y + h - 1) == n // 2
~~~

Here is why the physical lookup works. In the normalized coordinates let $r$ count shells from the inside, starting with a core of width five and height three. The panel with $r$ shells has width $12r+5$, height $12r+3$ and lower left corner

$
\left(4(q-r),\ 4\left\lfloor 3(q-r)/2\right\rfloor\right).
$

The core holds one 4 by 3 tile and the two holes. The next panel adds two outer columns of 4 by 3 tiles and an extra column against the right side of the old panel. Their counts are $4r+1$, $4r+1$ and $4r-3$. The remaining area consists of three rows of $4r-1$ tiles of size 3 by 4, split above and below as in Section 6. These five grids are pairwise interior-disjoint and cover exactly the difference of the two panels. The number added is $24r-4$. The count through panel $r$ is therefore $12r^2+8r+1$. At $r=q$ the three empty cells preclude an additional tile by area.

Number the core first and then the five grids of each shell, left to right in each row. Binary search for the first panel whose count exceeds a requested rank. For a point, find the first panel containing it instead. Each search takes $O(\log(q+1))$ arithmetic comparisons. Division and remainder then locate the row, column and tile within one of five grids. Common scaling multiplies the coordinates by the tile-side gcd. Any strip lost when rounding a scaled wall down is empty in this construction. For the upper bound, flooring the scaled tile coordinates of an arbitrary packing preserves separation, so the normalized area bound applies to the original walls too.

~~~sh
python3 -B audit_probe_tiles.py
~~~

[The physical check](audit_probe_tiles.py) compares every tile and every cell of five small boards against the independently generated shell layouts. It checked 3,429 physical tiles, 41,163 unit-cell queries and 24 original inputs up to a 2,057-bit tile count with both axis orders, wall remainders and scales including $2^{4096}+7$.

## What is proved

For $t$ given rectangular holes put $N=10+WH+W+H+a+b$ and $q=\lfloor H/(ab)\rfloor$. Theorem 1.1 gives $O((1+t+qt)\log N)$ bits for both systems together, beyond the input. For unit holes the factor before $\log N$ improves to $1+t+qt/a+qt/b$. Every supplied tiling has a record. Both verification and queries take deterministic time polynomial in the supplied bit lengths. The encoder can take polynomial time in numerical $N$.

1. A common set of paths from the bottom wall to the holes determines every answer. The reader combines the relevant hole circuits in the order forced by each run.
2. A [plane drawing](transport.pdf) gives short instructions for copying intervals of an array. The [encoder](encode_transport_probes.py) reads along the edges of a triangulation. [Interval calculations](transport_copies.py) locate the source of a copied block without following a long chain one step at a time.
3. The [word routines](transport_words.py) combine shared instructions, remove inverse boundary pieces and compute exact equality by recompression. The perimeter checks enforce the labels at shared points and around the whole board.

**What remains open** is a complete short proof that some packing exists for the [five original binary inputs](https://topp.openproblem.net/p55). For example, with no holes, 3 by 4 tiles and a 5 by 12 pallet, the consistency test passes because twelve is divisible by both moduli. The pallet cannot be tiled. A horizontal line away from the tile edges would have to fill five units using threes and fours. This separates the consistency test from geometric feasibility.

## Replay and verification scope

~~~sh
python3 -B audit_transport_copies.py
python3 -B audit_transport_words.py
python3 -B audit_transport_probes.py
~~~

- [Copy tests](audit_transport_copies.py) compare 39,639 interval systems against direct counting, 7,100 substring starts against direct values and 1,558 valid copy schemes against their literal arrays. They reject 7,318 cyclic proposals. Section 7 gives the translation-only running-time argument with fixed internal coordinates. The [revised schedule](https://mathreferee.dimensionreducers.ai/papers/human-agol-hass-thurston-knot-genus/polynomial-orbit-repair/) addresses the [earlier progress issue](https://mathreferee.dimensionreducers.ai/papers/human-agol-hass-thurston-knot-genus/panel/). Section 4 gives a separate polynomial algorithm via fixed-length word equations.
- [Word tests](audit_transport_words.py) include 840 group reductions, direct equality comparisons and slices, and large compressed examples. The routines use deterministic comparisons.
- [Physical checks](audit_transport_probes.py) compare 2,072 paths and 924 projected lists on twelve boards containing 471 ordinary tiles and 22 holes. The checks include overlaps between prescribed perimeters, all-vacant regions, arbitrary rectangular holes and the example with consistent labels but no tiling.

The general proofs are in the paper. These tests check specific cases. No end-to-end Lean verification is claimed. To build the PDF, unpack the source archive and run the following command three times in the fresh directory.

~~~sh
pdflatex -no-shell-escape -file-line-error -halt-on-error -interaction=nonstopmode bit-probes.tex
~~~
