# How to check a layout built from short intervals

[Paper](short-covers.pdf) · [LaTeX](short-covers.tex) · [Source archive](short-covers-arxiv.tar.gz) · [Reader](short_covers.py)

The problem asks whether at least `n` identical `a × b` tiles fit in `W × H`. Each tile can turn independently through 90 degrees, sides stay parallel to the pallet, and touching is permitted. All five inputs are positive integers. The exclusion proof covers arbitrary real translations.

## A packing on the exact boundary

Run from this directory with Python 3.10 or later, assertions enabled. These commands need only the standard library.

~~~sh
python3 -B short_covers.py 84509 4910 161 169 15250 --tile 15249
python3 -B short_covers.py 84508 4910 161 169 15250
~~~

The first request gives a layout for **15,250 tiles**. Its last tile begins at (84,348, 4,741) with width 161 and height 169. Its upper right corner is the upper right corner of the pallet. The preceding width is impossible.

A stack has twenty short rows, each containing twenty horizontal tiles, and ten tall rows of twenty-one vertical tiles each. Twenty-five stacks provide the requested count. The rows have widths 3,380 and 3,381. The nine extra units beyond 25 × 3,380 suffice because chosen short rows transfer width between neighboring groups of stacks. The proof also excludes every narrower packing, even if no such stacks are prescribed.

## Reading a certificate

~~~python
import short_covers

data = 84509, 4910, 161, 169, 15250
answer = short_covers.decide(*data)
assert answer is not None and answer.fits
plan = answer.witness
assert short_covers.verify(*data, plan)
assert plan.tile(15249) == (84348, 4741, 161, 169)
~~~

- `decide` returns a family decision or `None` if neither choice of the height axis passes the hypotheses. A failed recognition is inconclusive.
- `thresholds` recovers the axis order and row parameters from the five inputs. It checks the height, price and divisibility assumptions of Theorem 7.1. On a recognized orientation, `plan.width` is the minimum for the given available height.
- `verify` checks a positive certificate by arithmetic alone. For an explicitly supplied descriptor it allows extra height, width or tile capacity. An excess suffix of tiles can be omitted.
- `plan.tile(i)` returns the lower left corner, width and height in the original axis order. Indices run from zero through `plan.count - 1`. The order runs through lanes from left to right, packets from bottom to top, and tiles within each packet from left to right.

The reader uses the all-budget theorem. With integers K ≥ 3, h ≥ 1 and J ≥ 1, let s = Kh + J be the long count and f = (K − 1)(s + 1) − h the short count per stack. The separation requirement is s(b − a) < a with a < b. The step c = max(1, (K − 1)(h − J) + 1) must divide J. The condition includes every J ≥ h. The row-price restrictions for the transfer to arbitrary packings are additional. Theorem 8.1 supplies further existence certificates outside this range. The reader does not generate these further layouts.

## Testing against literal packings

~~~sh
python3 -B -m unittest -v test_short_covers
python3 -B audit_short_covers.py
python3 -B audit_cover_figures.py
~~~

The second command forms every short rank and job in 89 blocks. It compares 136,182 packet positions and 16,638 tile addresses to the compressed reader. Four sweeps of the tiles from the original inputs check containment, orientation and overlap for all 38,324 placements. Very large tests query selected tiles in layouts of up to 4,609 bits in the count. The last command checks the labels and extents of the illustrated tables and the packet layout. Only these audits expand examples. Both certificate verification and individual queries have polynomial bit cost.

This family leaves unrestricted [TOPP 55](https://topp.openproblem.net/p55) open.
