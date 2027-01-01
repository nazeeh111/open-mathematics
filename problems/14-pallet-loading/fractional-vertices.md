# When the optimum is an integer but the weights are not

A 17 by 19 pallet holds sixteen 5 by 4 tiles. Fractional packing allows
more placements by giving them weights, provided the total weight at
every point stays at most one. The best sum is still sixteen. Figure 1
of the [paper](fractional-vertices.pdf) gives an optimal vertex with
24 placements of weight one half and four of weight one. No mixture of
ordinary layouts can produce those weights.

The [article](fractional-vertices.pdf) describes every optimum for a
class with two tight price bounds, including finite weighted packings
with real translations. Two matrices describe the tile weights and
the remaining load on the gaps. Both have nonnegative entries and all
row and column sums one. Four inequalities per index compare the sums
in their initial rectangles. The map in Theorem 2.2 converts accepted
matrices to physical grids, and the proof recovers the matrices from any
optimum. See also the [partition bound](sharp-profiles.pdf).

Every denominator occurs. In particular the construction of Theorem 7.1
links blocks of five rows, forcing a weight of $2^{-n}$ at order $5n$.
Writing that denominator in full takes $n+1$ bits even though the
five input integers take only $O(\log(n+1))$ bits. The example limits
explicit rational encodings of arbitrary fractional vertices. An
ordinary optimum on the same pallet is available from two identity
matrices. [TOPP 55](https://topp.openproblem.net/p55) remains open.

## Replaying Figure 1

Run from this directory using Python 3.10 or later with the standard
library. [The reader](fractional_vertices.py) uses the Euclidean hull
calculation in [three.py](three.py).

~~~python
from fractional_vertices import Family, half, identity, vertex

board = Family(h=4, a=5, b=4)
print(board.instance)
print(board.counts)
for pair in (identity(4), half()):
    assert pair.check(board)
    assert vertex(pair)
    print(pair.denominator, len(list(pair.arrays(board))))
~~~

~~~text
(17, 19, 5, 4, 16)
(4, 12)
1 16
2 28
~~~

The first count is for width five and height four. The second is for
the rotation. The arrays in this example contain one tile each. With
two as denominator, the twenty-eight positive numerators sum to
thirty-two.

## A 26-bit proof for the ordinary pallet

An order bit and five integers specify the family. Each integer uses
the bit length of the larger wall. The first bit says whether to
exchange the two input tile sides. The next fields give $h,q,p,r,s$.
The test includes both exact capacity equations, with no array
expansion. For the example above a reader can go straight to tile 15.

~~~python
from fractional_vertices import read_word

word = "00010000001000010000100001"
reader = read_word(17, 19, 5, 4, 16, word)
assert reader is not None
print(reader.tile(15))
assert read_word(17, 19, 5, 4, 17, word) is None
~~~

~~~text
(12, 15, 5, 4)
~~~

Use zero-based tile numbers in the identity layout. Every accepted
request can take the first $n$ of its tiles. Rejection of an arbitrary
proposed word leaves other packings possible.

## Other examples

~~~python
from fractional_vertices import Family, chain, denominator

for pair in (denominator(7), chain(3)):
    h = pair.h
    board = Family(h, h + 1, h)
    assert pair.check(board)
    print(board.instance, pair.denominator)
~~~

~~~text
(101, 109, 11, 10, 100) 7
(226, 239, 16, 15, 225) 8
~~~

* `Family(h, a, b, q, p, r, s)` sets the two horizontal prices to
  $q,p$ and the vertical prices to $r,s$ in that order. Prices default
  to one. The constructor checks the hypotheses of the theorem,
  including the actual capacities.
* `Pair(Z, V, d)` takes square matrices of orders $h$ and $h-1$.
  Store numerators as integers with common positive denominator $d$.
  Row zero is the bottom row. Index a matrix by row, then column in
  Python. The paper writes column first. The constructor checks both
  matrices and all the interlacing conditions.
* `pair.arrays(board)` yields grids. `grid.tile(i)` returns a tile's
  lower coordinates, width, height and weight numerator from its
  zero-based row-major index. The first row is at the bottom.
* `pair.check(board)` verifies the counts and loads directly. It adds
  the weights of entire rectangular arrays and the missing weights on
  the crossing rectangles by four signed corner updates per rectangle.
  Equality to the full board follows by taking rectangular partial sums.
  It never iterates through individual tiles in a grid.
* `vertex(pair)` uses exact integer elimination on the tight equations
  in the positive matrix coordinates. The input matrices are explicit.
  In particular `chain(n)` builds matrices of order $5n$, with work
  polynomial in their order, which can be exponential in the input bits.

## Verification

~~~sh
python3 -B audit_fractional_vertices.py
~~~

The [audit](audit_fractional_vertices.py) enumerates 5,988 pairs of
half-integral matrices through order four. Of these, 428 pass the
interlacing tests. It checks all physical loads and compares two exact
rank calculations, one in matrix coordinates and one on individual
placements and saturated unit cells. They agree on 188 vertices in the
sample. The script checks other denominators through sixteen, the
first five chains and eight nonunit price examples. The ordinary reader agrees
with 2,065 explicit tile positions and accepts a 4,101-bit request
on the unit-price family of order five times two to the power 2,048.
A separate compressed test checks a tile count with 8,199 binary digits and
queries 429 individual positions. Finite checks supplement the proofs.

The [source archive](fractional-vertices-arxiv.tar.gz) contains only
[fractional-vertices.tex](fractional-vertices.tex), including all five
vector figures. Extract it in a fresh directory and run the following
command three times with pdfLaTeX, amsart, lmodern, mathtools, booktabs,
microtype and TikZ available.

~~~sh
pdflatex -no-shell-escape -file-line-error -halt-on-error -interaction=nonstopmode fractional-vertices.tex
~~~
