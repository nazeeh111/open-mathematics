# One tile below the area bound in pallet loading

The [paper](below-area.pdf) gives a packing in at most **nine grids**. The result is a one-tile interval for the optimum. Only the last tile may be in doubt.

Use reduced dimensions. The tile sides $a,b$ are coprime integers at least two. Set $P=ab$, $N=\lfloor WH/P\rfloor$ and $t=WH-NP$. Assume $1\le t<\min(a,b)$, $W\equiv\pm1\pmod a$ and $H\equiv\pm1\pmod b$, with either sign chosen independently. If each wall length can be written as $ia+jb$ with nonnegative integers $i,j$ in at least two ways, then $N-1$ tiles fit. No assumption is made about the layout of an unrestricted optimum.

For example, $339$ of the $340$ tiles allowed by area fit on a $181\times186$ pallet with $9\times11$ tiles. Here [the exact complementary-residue criterion](diagonal-arrays.pdf) excludes the final tile. The negative-sign example with $5\times7$ tiles uses all nine grids in the construction. We do not claim nine is the least possible number.

## Reading a certificate

The [constructor and reader](below_area.py) accept the original positive integer wall lengths first, then the two tile lengths. They accept either order on both axes. Each grid gives left and bottom coordinates, tile width and height, and column and row counts. Indexing starts at zero. The reader tests bounds, orientation, separation and total capacity directly on the original dimensions.

~~~python
from below_area import Reader, Consecutive, certificate, dimensions, verify

board = (181, 186, 9, 11)
grids = certificate(*board)
packing = Reader(*board, grids)
assert packing.count == 339 and packing.waste == 105
assert packing.tile(0) == (0, 0, 11, 9)
assert verify(*board, 339, grids)
assert not verify(*board, 340, grids)

other = dimensions(5, 7, 2, 1, 1, -1, -1)
assert other == (54, 83, 5, 7)
plan = certificate(*other)
assert len(plan) == 9 and Reader(*other, plan).count == 127
~~~

An absent certificate means that the construction did not apply. A rejected certificate rules out that particular witness. Neither test proves that the requested count is impossible.

## Why the two filling sums matter

For consecutive tile sides $a,a+1$ and $W=a(a+t)-1$, $H=(q+1)a(a+1)+a-(a+1)t$, the width has only one filling sum. If $t(q+1)\le a-2$ then the true gap from the area floor is $a-1-t(q+1)$. If $t$ divides $a-2$, the first $q$ admitting the penultimate count is $(a-2)/t-1$. The class below gives the indexed optimum in the first range, and a witness for one below the area bound at subsequent heights in the divisible case.

~~~python
from below_area import Consecutive

small = Consecutive(5, 1, 0)
assert (small.width, small.height, small.count) == (29, 29, 25)
assert small.exact
assert Consecutive(5, 1, 1).count == 55
assert Consecutive(5, 1, 2).count == 85
assert Consecutive(5, 1, 3).count == 114
~~~

Run `python3 -B audit_below_area.py` next to the [source](below-area.tex) and the reader. The [audit](audit_below_area.py) reads the four drawn layouts from the source, replays small examples cell by cell, checks every sign choice and compares the filling sums with enumeration. These are finite supporting checks. The mathematical arguments are written proofs, available in a [single-source archive](below-area-arxiv.tar.gz).

Nazeeh Abdul-Hadi chose the problem and directed the investigation, verification and presentation. OpenAI Codex developed the arguments, programs, text and figures.
