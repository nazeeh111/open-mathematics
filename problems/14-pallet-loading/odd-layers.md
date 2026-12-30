# Four exact values for odd layers

[The article](odd-layers.pdf) studies identical rectangles with independent quarter turns. A row bound keeps starts on the short axis. The full placement bound requires actual two-dimensional positions. On the proved family, their losses from the best single product price differ by a factor that can be exponential in the five-field input length.

For example, the pallet with walls 141 and 37 and tile sides 6 and 7 has the following optima.

| Quantity | Value |
|---|---:|
| Single product of cell prices | 124 |
| Column relaxation | 124 |
| Row relaxation | 4463/36 |
| Fractional placement optimum | 743/6 |
| Whole-tile optimum | 123 |

The paper proves a complete answer on its family only. An unmatched instance remains undecided.

## Reader

Use Python 3.10 or later with the standard library. All five fields are positive integers. Physical coordinates use the original wall order. Boxes have exclusive upper ends. A certificate proves a capacity, so even a request for too many tiles can have a valid capacity certificate. Compare the requested count with that capacity to obtain the answer.

~~~python
import odd_layers as odd
from fractions import Fraction

args = (141, 37, 6, 7, 124)
plan = odd.recognize(*args)
bits = odd.encode(*args, plan)
assert odd.read(*args, bits) == plan
assert odd.verify(*args, plan)
assert odd.decide(*args) is False
assert odd.decide(141, 37, 6, 7, 123) is True
assert plan.values == (124, Fraction(4463, 36), Fraction(743, 6), 123)
assert plan.price(0, 0, 141, 37) == Fraction(743, 6)
assert plan.price(0, 0, 141, 37, single=True) == 124
assert (plan.occurrences, plan.denominator) == (4458, 36)
assert plan.whole(122) == (132, 30, 6, 7)
x, y, w, h = plan.occurrence(4457)
assert plan.price(x, y, x+w, y+h) == 1
~~~

The positive packing has two grids. For a smaller request, keep its first requested number of tiles. Fractional occurrences have weight one divided by the plan denominator. Coincident occurrences add their weights. The methods for whole tiles, fractional occurrences, row and column starts, and prices use indexed arithmetic without board-sized loops. The row bound always refers to rows parallel to the longer wall. When the board is transposed this is the physical column relaxation.

The price reader pulls its factors back through maximum fitting sums even when both length pairs agree. The displayed price in the article and the reader's pulled-back price can assign different values to individual cells. Both attain the stated optimum and cover every placement.

## Reproduction

~~~sh
python3 -B odd_layers.py
python3 -B audit_odd_layers.py
~~~

The audit uses length-by-length recurrences for the support map on small cases, literal occurrence lists and swept physical loads, both projection checks, and indexed queries and bit-string mutations on large instances. These tests supplement the general mathematical proofs. The source-only archive contains a single TeX file with all figures and bibliography entries. Extract it and use three passes of pdfLaTeX.
