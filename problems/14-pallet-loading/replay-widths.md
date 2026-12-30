# How a change in width affects the last tile

The examples below have the same five inputs as [TOPP 55](https://topp.openproblem.net/p55). Each tile can be placed horizontally or vertically and may touch its neighbors. All counts are exact integers except where a weight is explicitly mentioned. Use Python 3.10 or later, with assertions enabled, from this directory.

## One more unit of width

[Open the visual proof](https://nazeeh111.github.io/research/pallet-loading/#one-unit) · [Paper](packet-rounds.pdf) · [Source](packet-rounds.tex) · [Archive](packet-rounds-arxiv.tar.gz)

Three rows of fifteen horizontal tiles and one row of nineteen vertical tiles fit on a $137\times30$ board. Why can't we add one more? Put marks in certain unit cells. A tile at any allowed position contains at least seven marks. There are only 454 marks. For disjoint tiles, $7n\le454$, hence $n\le64$. The [drawing on page 28](packet-rounds.pdf#page=28) explains the short repeating pattern. If the origins are real, round each coordinate down first. A separating distance of an integer number of units is preserved. For fractional packings, tiles covering a common cell after rounding already had pairwise interior intersections. A finite collection of axis-parallel rectangles with this property shares an open rectangle, so rounding also preserves the load bound.

At width 138, groups of four vertical tiles begin alternately at heights 0 and 14. This lets the horizontal packets use the same narrow gaps at different heights. The [binary reader](packet_rounds.py) verifies the inequalities for the entire layout. Its record uses two flag bits and ten integer fields, each as long as the longest original input field.

~~~python
import packet_rounds as p
from cyclic import verify_grids

args = (138, 30, 7, 9, 65)
answer = p.decide(*args)
assert answer.fits
code = p.encode(*args, answer.witness)
assert len(code) == 82
layout = p.read(*args, code)
assert layout and p.verify(*args, layout)
print(layout.tile(64))
assert p.read(*args, code + "0") is None
assert not p.decide(137, 30, 7, 9, 65).fits

# Optional small illustration only. The reader does not perform this loop.
assert verify_grids(*args, [layout.tile(i) for i in range(65)])
~~~

The positions above are in units of the common divisor of the tile sides. The next reader uses the original physical units.

## How much does a row test lose?

If we retain just the total weight of tiles starting at each height, the best possible total on the narrow board is $1819/28$. Demanding actual positions lowers this to $454/7$. The difference is $3/28$ of a tile. In the perpendicular direction, retaining start columns only, the relaxation reaches 65. Only the final ordinary count answers the original question.

~~~python
from fractions import Fraction
import exact_rounds as e

for u in (2, 10, 2**500 + 1):
    args = 60*u + 17, 13*u + 4, 3*u + 1, 4*u + 1, 65
    p = e.recognize(*args)
    assert e.verify(*args, p)
    assert e.read(*args, e.encode(*args, p)) == p
    assert p.values == (65, Fraction(1819, 28), Fraction(454, 7), 64)
    assert p.price(0, 0, *args[:2]) == p.values[2]
    assert e.decide(*args) is False
    assert e.decide(*args[:4], 64) is True
    print(p.whole(63), p.occurrence(p.occurrences - 1))
~~~

The code certifies four values. A valid capacity record can prove that a large request fails. To verify a YES, compare the requested count with the fourth entry. Each weighted occurrence has weight $1/(2(3d+1))$ in Theorem 12.1. The [35-run replay](exact137.py) and [symmetric marks](audit137.py) give another optimal pair. The [two-product calculation](rank137.py) attains the same price with two column factors and two row factors. The prefix map in the general reader can redistribute individual cell prices even between equal boards. The total and all placement inequalities are preserved.

Here is an example in which **the number of tiles also grows exponentially**. No verification step loops over that number.

~~~python
import exact_rounds as e

d = 2**1024
t = 3*d
a, b = 3*d + 1, 4*d + 1
W, H = 3*t*b + d, 3*a + b
args = W, H, a, b, 13*t - 1
plan = e.recognize(*args)
assert e.verify(*args, plan) and e.decide(*args)
assert not e.decide(W, H, a, b, 13*t)
assert plan.price(0, 0, W, H) == plan.values[2]
assert len(e.encode(*args, plan)) == 3*max(args).bit_length()
print(plan.occurrences.bit_length(), plan.denominator.bit_length())
~~~

The [odd-layer extension](odd-layers.md) makes the ratio of the two losses arbitrarily large. The older [short-strip theorem](pallet.tex) already covers the ordinary optimum at the two small opening widths. The new comparison concerns exact weighted optima, compressed layouts and the width at which each test first succeeds.

## Checking a price

A price gives a negative answer when every placement costs at least one and the total is below the requested count. The [two-product paper](marked-prices.pdf) optimizes a specific family of prices on both wall orders. It proves the reduction from two real parameters to a short rational record. For the opening example it is enough to read 29 bits.

~~~python
from fractions import Fraction
from marked_prices import box
from price_record import read

board = 137, 30, 7, 9
bits = "01110100110111111010011110111"
p = read(*board, 65, bits)
assert (p.z, p.v) == (Fraction(4, 3), Fraction(9, 7))
assert box(*board, p, 0, 0, 137, 30) == Fraction(1819, 28)
assert read(*board, 64, bits) is None
~~~

The first bit chooses a wall. For each of four integers, count the ones up to the next zero and read that many digits. This gives the two numerators and two denominators in alternating order. The proof uses the worst score on a width prefix and assigns extra weight to selected rows. A finite set of formulas bounds every interval in both orientations, including locations between the marks. The verifier needs no list of the pallet cells. Failure of this price test carries no positive implication.

## Other width thresholds

A packet is one horizontal row of equal tiles in a single orientation. A stack gives the order of packets from bottom to top. When one packet type is a little wider, arranging its heights carefully may save a unit of width. A lower bound on simultaneous packets does not by itself say where the stacks go. Each positive reader below gives coordinates as well. The widths in this table are the first feasible ones for the indicated counts.

| Height | Tile sides | Count | Width | Construction |
|---:|---:|---:|---:|---|
| 3,031 | 141, 151 | 8,127 | 57,088 | [Staggered packets](general_lanes.py) |
| 9,005 | 305, 321 | 24,123 | 262,273 | [Two exceptional tracks](two_track_reader.py) |
| 2,847 | 121, 129 | 4,589 | 25,160 | [Nonintegral stretching](track_stretch_code.py) |
| 4,910 | 161, 169 | 15,250 | 84,509 | [Short intervals](short-covers.md) |
| 2,015 | 205, 239 | 3,127 | 76,037 | [Majority of tall packets](cover_bounds.py) |
| 3,264 | 193, 209 | 4,669 | 57,701 | [An additional block of 23](cover_second.py) |
| 39,784 | 1,261, 1,324 | 104,746 | 4,395,743 | [Nine repeatable blocks](repeated_blocks.py) |

The commands exercise both sides of the thresholds and query the last tile of the 43-lane construction in physical units. The last two commands check an example where the placement string has 93 bits.

~~~sh
python3 -B -m unittest -v test_packet_readers
python3 -B - <<'PY'
from two_track_reader import decide, verify, tile
args = (262273, 9005, 305, 321, 24123)
record = decide(*args).witness
assert verify(*args, record)
print(tile(*args, record, 24122))
assert not decide(262272, *args[1:]).fits
PY
python3 -B repeated_blocks.py 4395743 39784 1261 1324 104746 --tile 12345
python3 -B repeated_blocks.py 4395742 39784 1261 1324 104746
~~~

In [the 43-lane construction](two-tracks.pdf), the fields are one axis flag and the positive integers $h,J,t,p,q$. The two integers $h,J$ specify $s=3h+J$ and $f=2(s+1)-h$, the counts of tall and short packets per stack. Verify $2J\le h\le5J-2$. In units of the common divisor let $a<b$ be the sides and require $0<s(b-a)<a$ and $\delta=pa-qb>0$. The construction needs height $fa+sb$ and width $tqb+\lceil16t/43\rceil\delta$ to hold $t(fq+sp)$ tiles. All five fields are bounded by a wall length on acceptance. To find one tile, divide its index by the tile count per lane $fq+sp$, then binary search the strictly increasing number of tiles before each packet in that lane. A call to [the schedule](two_tracks.py) gives the number of earlier tall packets and the horizontal offset. The 43-lane theorem checks the whole family of offsets. Negative answers additionally use the price hypotheses in [the general threshold reader](general_lanes.py).

For a plan verified by [the track reader](track_bounds.py), use the [indexed construction](track_stretch.py) when the original routine would expand an array. It can realize a different arrangement at the same width.

~~~python
import track_bounds as tracks
from track_stretch import tile
from track_stretch_code import read, write, lookup

args = (25160, 2847, 121, 129, 4589)
p = tracks.decide(*args).witness
assert tracks.verify(*args, p)
code = write(*args, p)
assert len(code) == 91 and read(*args, code) == p
assert tile(p, 4588) == lookup(*args, code, 4588)
print(tile(p, 4588))
~~~

## Recursive descriptions

The [chain and cut paper](chain-cuts.pdf) allows any earlier [recursive chain](recursive-chains.pdf), horizontal cuts, width-period extensions and a restricted form of vertical cut. Write $p$ for the number of ways to fill the chosen width using the two tile lengths, beyond the first. Write $K$ for allowed waste, $L$ for total input length and $a<b$ for the reduced tile sides. A fitting layout in this enlarged class implies the existence of a certificate with at most

$$
 (1+K/(a\sqrt b))(CL)^{C(p+1)}
$$

bits for an absolute constant $C$. This proves polynomial size for fixed $p$ and polynomial $K/(a\sqrt b)$, regardless of the number of height representations. The proof uses a rearrangement at each fixed width count, followed by a bound on the number of turns in the remaining column heights. The time to search for the record is a separate question.

~~~python
from chain_cuts import encode, Reader, verify
from test_chain_cuts import opening, sharp

args = 69, 66, 3, 8, 189
bits = encode(opening())
assert len(bits) == 203 and verify(*args, bits)
print(Reader.from_bits(*args[:4], bits).tile_at(188))
data, program = sharp(2**4096 + 79)
bits = encode(program)
assert verify(*data, bits)
print(data[-1].bit_length(), len(bits))
~~~

The first board allows 189 tiles. Full edge-to-edge cuts alone allow 188. A failed search within one recursive class does not exclude other packings.

## Reproduce the checks

Run from this directory with assertions enabled. Some audits deliberately expand small instances or inspect every position in a drawing. These are separate replays, outside the verification algorithms.

~~~sh
python3 -B -m unittest test_chain_cuts test_packet_rounds test_packet_readers
python3 -B -m unittest test_track_bounds test_track_stretch test_short_covers
python3 -B -m unittest test_cover_bounds test_repeated_blocks
python3 -B audit_chain_cuts.py
python3 -B audit_round_prices.py
python3 -B audit_exact_rounds.py
python3 -B opposite_rows.py
python3 -B audit_odd_layers.py
python3 -B audit_profile_tall.py
python3 -B audit_stretch_plateau.py
python3 -B audit_block_tables.py
python3 -B audit_layered_flows.py
python3 -B audit_winding_two.py
~~~

See also [two vacancies](replay-two-vacancies.md), [three units of waste](replay-three-units.md), [crossing times](replay-crossing-times.md), [a proof in 3,177 bits](peak-bits.md) and [the 684-board comparison](replay-counts.md#cover-iiib).
