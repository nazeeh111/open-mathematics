# Reading a certificate on the original pallet

A positive certificate has to exhibit enough disjoint rectangles in either permitted orientation. A bound on a restricted family of layouts cannot disprove a packing by another method. For a decision, the scripts below start from the five original integers or construct them from explicit parameters. All Python commands in this guide run from the pallet-loading directory with Python 3.10 or later and assertions enabled.

## What the choice of a certificate changes

Consider a $41\times41$ square with $4\times5$ tiles. Four rectangular grids hold at most 83 tiles. The [78-bit example](corner-83.bits) proves that 83 fit. A different layout with eight grids fits 84. The [four-grid guide](corner-grids.md) explains both constructions, and the [growth guide](grid-growth.md) shows how the loss from fixing the number of grids can be exponential. [Lean](lean/README.md#the-four-grid-word) proves the equivalence of accepted words and grid certificates with sufficient capacity, together with soundness for real placements.

The distinction also arises for more general recursive certificates. Let $p$ be the number of ways of writing the width as a nonnegative integer combination of the tile sides, less one. Define $q$ similarly using height. On the complementary residue family of [Two vacancy tables](corner-pairs.pdf), recursive chains with arbitrary full cuts admit an exact threshold. Some packings pass the ordinary geometric test even when this threshold rules out every such chain.

~~~python
from corner_pairs import board, bounds
from corner_pass import decide, sweep, check

args = (755, 1349, 13, 15, 5223)
record = bounds(*args[:4])
assert record.lower == record.upper == 5222
assert decide(*args) is True
plan = sweep(*args[:4])
assert check(*args, plan)
print(plan.tile_at(5222))

for t, answer in ((6, False), (7, True)):
    data = board(11, t, 1, 1)
    assert decide(*data) is answer
    print(data, answer)
~~~

Here `tile_at` counts from zero. Each value of $t$ specifies a different board and target. Six and seven are the respective amounts of wasted area if the area floor is attained. The two-rank obstruction for six applies to unrestricted packings. For seven, the sweep gives actual tile positions.

~~~sh
python3 -B -m unittest -v test_corner_grids test_corner_pairs test_corner_pass
python3 -B audit_corner_grids.py
python3 -B audit_grid_growth.py
python3 -B audit_corner_pairs.py
python3 -B audit_corner_pass.py
~~~


## From necessary conditions to an exact answer

On the same residue family, [the diagonal-array theorem](diagonal-arrays.pdf) decides **every count**, allowing all axis-aligned placements and independently chosen orientations. Normalize by the tile gcd, rounding both walls down. Write $b=a+2$ with $a\ge3$ odd and let $P=ab$. Both walls must be nonnegative sums of the two lengths. In some order they satisfy
$$
 (W,H)\equiv(1,t)\pmod a,\quad (W,H)\equiv(-t,-1)\pmod b,
 \qquad 1\le t\le a-2 .
$$

The area floor $N=\lfloor WH/P\rfloor$ would leave $t$ cells. Put $r=\lfloor t/2\rfloor$ and use the counts $p,q$ above. If $t=1$, the answer at $N$ is always yes. Otherwise require $p,q\ge1$. With these two conditions met, the remaining test is as follows. Brackets equal one for a true condition and zero otherwise.

| Parity | Condition for $N$ tiles |
|---|---|
| Even $t$ | $r\le 2pq+2-p-q-[p+q\text{ odd}]$ |
| Odd $t$ | $r\le 2pq+[p,q\text{ both odd}]$ |

If the area floor is impossible then the exact optimum is $N-1$. The [decision and coordinate reader](diagonal_arrays.py) uses binary arithmetic. Its [layout](diagonal_reader.py) and [labels](diagonal_template.py) use a bounded collection of small arrays and arithmetic progressions. The proof checks polynomial identities on all repetition counts, so the input does not have to bound the size of an expanded array.

~~~python
from diagonal_arrays import Pallet
from corner_pairs import board

for a,t,p,q in ((13,10,2,2), (17,14,2,2), (17,15,2,2), (5,3,0,0)):
    W,H,u,v,N = board(a,t,p,q)
    case = Pallet(W,H,u,v)
    print(W,H,t,case.capacity,case.tile(case.capacity-1))
    assert case.fits(N) == (t in (10,15))
    assert case.fits(N-1) and not case.fits(N+1)

p = q = 2**256
a, t = 2**516+1, 4*p*q+1
W,H,u,v,N = board(a,t,p,q)
case = Pallet(W,H,u,v)
assert case.fits(N)
print(N.bit_length(), case.tile(N//2))
~~~

The [finite verifier](verify_interpolation.py) is printed in the paper. Run it with assertions enabled. It checks 518 template families with 1,406 sample arrays, 90,782 local windows and 854 opposed pairs. This is a step in the computer-assisted proof. The other checks compare explicit geometries, small extrema and scaled data. They serve as independent replays of the implementation. These parts have no Lean certification.

~~~sh
python3 -B verify_interpolation.py
python3 -B audit_diagonal_limit.py
python3 -B audit_diagonal_reader.py
python3 -B audit_diagonal_shortfall.py
python3 -B audit_diagonal_inputs.py
python3 -B diagonal_arrays.py 560 569 13 15 1634 --index 901
~~~

## Consecutive counts

Let the tile sides be 121 and 129, and fix the height at 2,847. Starting at width 25,149, a change of only fourteen units takes the maximum from 4,586 through 4,589. The [first paper](zero-width.pdf) proves the two changes next to a multiple of the long tile side. The [second](consecutive-width.pdf) extends the comparison to an interval containing exponentially many consecutive count levels.

| Width | Lower bound | Upper bound |
|---|---:|---:|
| 25,149 | 4,586 | 4,586 |
| 25,150 | 4,586 | 4,587 |
| 25,151–25,155 | 4,587 | 4,587 |
| 25,156–25,159 | 4,588 | 4,588 |
| 25,160–25,163 | 4,589 | 4,589 |

The gap in this table is specific to the two readers. A bit chooses one of two candidate constructions. Keep the same bit and reader when querying different tiles of one packing.

~~~python
import consecutive_width as series
import zero_width

for W in range(25149, 25164):
    args = (W, 2847, 121, 129)
    lo, hi = series.bounds(*args)
    assert (lo, hi) == (4586, 4587) if W == 25150 else lo == hi
    answer, bit = series.decide(*args, lo)
    assert answer and series.verify(*args, lo, bit)
    assert series.decide(*args, hi+1) == (False, None)
    print(W, lo, hi, series.lookup(*args, lo, bit, lo-1))
assert series.decide(25150, 2847, 121, 129, 4587) is None
data = (25155, 2847, 121, 129, 4587)
assert zero_width.decide(*data) == (True, "1")
assert zero_width.lookup(*data, "1", 3000) == (16685, 1355, 121, 129)
~~~

~~~sh
python3 -B audit_zero_width.py
python3 -B audit_zero_ranges.py
python3 -B audit_zero_figures.py
python3 -B audit_near_width.py
python3 -B audit_consecutive_width.py
python3 -B audit_consecutive_figures.py
~~~

## Many layers

A column filled by whole tiles has two counts, one per orientation. The [grid theorem](rank-grids.pdf) bounds the number of grids needed for a family with unique counts in a full column. Its [first example](replay-rank-grids.md) uses 312 grids. A [second construction](replay-flexible-layers.md) also handles many more layers, using grids and staircases. Both allow direct queries indexed from one.

For the [lifted schedule](lifted-schedule.pdf), the two bits specify how to order the axes and tile sides. The formulas then determine all the positions. The second board below fails the rounding test in the paper.

~~~python
import lifted_schedule as lift
import flexible_layers as flex

args = (133217147, 1661884, 11303, 11223, 1745252)
p = lift.decide(*args)
bits = lift.encode(*args, p)
assert len(bits) == 2 and lift.read(*args, bits) == p
assert lift.read(*args, bits+"0") is None
assert lift.decide(201719790, 899701, 13521, 13414, 1000644) is False
args = (133268927, 1752520, 11234, 11155, 1863751)
cert = flex.decide(*args)
assert flex.verify(*args, cert)
assert len(cert.panels[0].boxes) == 250
print(cert.tile(1), cert.tile(args[-1]))
~~~

The [extension proof](layer-extension.pdf) also establishes an existence bound for at most two repeated panels with a constant depending on the fixed parameters. It does not compute a general list of starting panels. The [verifier](layer_extension.py) checks an arbitrary supplied panel certificate without expanding the repeats. Failure to produce a panel by a particular construction is inconclusive.

~~~sh
python3 -B audit_rank_grids.py
python3 -B audit_lifted_schedule.py
python3 -B audit_layer_extension.py
python3 -B audit_flexible_layers.py
~~~

## More ways to exclude a tile

The [residue windows](residue-windows.md) guide gives two four-grid layouts and the independent argument excluding one more tile. The [signed blocks](signed-blocks.md) guide replays a 183-bit positive word and a cancellation argument giving a sharp upper bound. The [price guide](replay-price-ranks.md) treats ordinary versus fractional packings, and the storage cost of answering placement queries for a given price. A lower bound on describing every such price does not require a long witness for any one packing.

The [combined readers](packing_readers.py) are used by [both dispatchers](additional_bounds.py). Their [tests](test_packing_readers.py) compare adjacent counts, transposed boards and common scale changes with unused wall remainders. Some boards match several tests, and the first available proof can differ. Run the following examples to see which construction or obstruction the dispatcher selects.

~~~sh
python3 -B -m unittest -v test_packing_readers test_residue_windows test_offset_windows test_signed_blocks
python3 -B classify.py 80874 5102 221 341 5474
python3 -B classify.py 80874 5102 221 341 5475
python3 -B classify.py 755 1349 13 15 5223
python3 -B classify.py 7474 721 55 61 1606
python3 -B classify.py 133217147 1661884 11303 11223 1745252
~~~

The results in order are YES, NO, YES, NO and YES. An UNKNOWN on another input means the tests left the request undecided. All proofs except the specific statements listed in the [Lean index](lean/README.md) are written mathematics. The finite checks and negative tests of malformed certificates complement those proofs.

Nazeeh Abdul-Hadi selected TOPP 55, directed the investigation and set the requirements for the proof, verification and presentation. OpenAI Codex developed the mathematical arguments, code, figures, articles and automated checks. Unrestricted membership in NP remains open.
