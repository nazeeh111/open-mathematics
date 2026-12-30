# Replaying the rank results

The [paper](price-ranks.pdf) studies prices on unit cells. Every possible tile placement must cost at least one. Any such price is an upper bound on the number of nonoverlapping whole tiles. An exact minimum among prices of restricted rank can still exceed the physical packing optimum.

The [source archive](price-ranks-arxiv.tar.gz) contains only [price-ranks.tex](price-ranks.tex), with all eight figures drawn in TikZ. Extract it to an empty directory. Run pdfLaTeX on that file three times with shell escape disabled. The bibliography and figures need no external files.

## A decision and an upper bound

Run these examples in the pallet-loading folder with Python 3.10 or later. Use the repository's `three.py` alongside the readers. It supplies the Euclidean upper hull for `farey_price.py`. No external solver is needed.

```python
from fractions import Fraction
import farey_price
import fixed_totals
import price_grids
import price_ranks
import two_products

data = (20, 20, 3, 5, 26)
p = price_ranks.recognize(*data)
assert price_ranks.verify(*data, p)
assert price_ranks.read(*data, price_ranks.encode(*data, p)) == p
assert p.price(0, 0, 5, 3) == 1
assert p.optimum == Fraction(186, 7)
assert p.target == 26 and p.rank == 3
assert p.whole(0) == (0, 0, 5, 3)
assert p.occurrences == 160
assert price_ranks.decide(*data)
assert price_ranks.decide(20, 20, 3, 5, 27) is False

assert two_products.bound(*data).value == Fraction(133, 5)
assert farey_price.bound(33, 33, 7, 11, 14).value == Fraction(40, 3)
assert price_grids.decide(84, 49, 5, 7, 117)
assert price_grids.decide(84, 49, 5, 7, 118) is False
```

The five inputs are the two wall lengths, the two tile lengths and the requested count. All are positive integers. Each `decide` returns `True` for a proved packing, `False` for a proved exclusion, or `None` if that test is inconclusive. A reader's `verify` checks the asserted price or capacity against the dimensions independently of the requested count. Use `decide` to compare with that count.

A grid records a starting point, two tile lengths, and the numbers of columns and rows. Bounding boxes of positive grids must be contained and have disjoint interiors. A smaller requested count uses a prefix of the indicated order. All placements are tuples `(x, y, width, height)`. Box queries take `(x0, y0, x1, y1)` with the upper endpoints excluded.

## A large example without expansion

Here both tile lengths, the wall lengths and the count are exponential in the bit length. The tile lengths are coprime. The script reads the final whole tile and final weighted placement and checks the price on that tile. The special subset construction has small ordinary rank and exponentially large nonnegative rank. A different optimal price with three products exists on the same board.

```python
import fixed_totals
import price_ranks

t = u = 1 << 128
a = 3*u + 1
b = (3*t + 2)*u + t + 1
data = (4*b, 4*b, a, b, 16*t + 10)
p = price_ranks.recognize(*data, h=t)
assert price_ranks.verify(*data, p)
assert p.rank == t + 2
last_whole = p.whole(p.target - 1)
(x, y, w, h), weight = p.occurrence(p.occurrences - 1)
assert weight > 0 and p.price(x, y, x+w, y+h) == 1

s = fixed_totals.choose(*data, "subsets")
assert fixed_totals.verify(*data, s)
assert fixed_totals.read(*data, fixed_totals.encode(*data, s)) == s
assert s.rank == 4 + 127*128//2
assert s.nonnegative[0] > 1 << 74
assert s.price(0, 0, 4*b, 4*b) == p.optimum
```

The ordinary and weighted witnesses, and prices of equal ordinary and nonnegative rank `h+2`, use padded binary fields for `t,h`. The fixed-total constructions use one style bit followed by `t,1`. The style `circle` uses rational unit vectors. The style `subsets` uses intersection sizes of pairs of subsets. The name refers to their placement sums on the original square. Transferring the prices can make those sums distinguish the matrices. The full fixed-total theorem allows arbitrary real doubly stochastic matrices. Only explicit subfamilies have a claimed short representation.

## Exact replays

Run with assertions enabled. The small examples deliberately expand whole placements, cell prices or interval matrices. Large instances use indexed queries. All checks use integer or rational arithmetic.

```sh
python3 -B audit_two_products.py
python3 -B audit_rank_schur.py
python3 -B audit_price_grids.py
python3 -B audit_farey_price.py
python3 -B audit_rank_seed.py
python3 -B audit_price_ranks.py
python3 -B audit_price_profiles.py
python3 -B audit_fixed_totals.py
python3 -B audit_price_totals.py
python3 -B audit_price_tables.py
python3 -B audit_query_bounds.py
python3 -B audit_price_ideals.py
python3 -B audit_price_metric.py
```

The Schur test checks the projected inequalities on formal admissible excesses. The seed replay uses an independent weighted packing and an alternative family of equivalent boards. The profile tests check actual tile coordinates, ranks after transfer, and the loss of equality of placement sums. The exact table replay separates placement totals of different rank-three optima, even after imposing a logarithmic bit limit on every rational cell price. Its counting bound concerns a description capable of representing every such table. It leaves the possibility of short decision certificates intact. Finite tests complement the mathematical proofs. No claim of solving TOPP 55 in general or of full Lean verification is made.

## Approximate queries

The code in `price_ideals.py` stores an order ideal as a family of monotone sequences. Its input is a known valid height function, nonincreasing along each axis. The accuracy proof concerns a correctly encoded answer table, with the encoder allowed to inspect the original price. The decoder uses random access to the bits. Its outputs approximate placement prices and cannot substitute for verified upper bounds.

```python
import price_ideals
dims = (2, 3, 4)
array = [[4, 3, 1], [3, 2, 0]]
code = price_ideals.encode(dims, lambda i, j: array[i][j])
assert price_ideals.query(dims, code, 1, 1) == 2
```

The query replay uses independent subset ranks to describe monotone paths. The indexed replay compares its separate binary code on the same data, then checks individual heights on a box with a 513-bit dimension. The metric replay tests the approximation thresholds and the two ways to separate stochastic matrices in the last corollary.
