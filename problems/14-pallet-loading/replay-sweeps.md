# The last tile on a nearly full pallet

Does a $314\times142$ pallet hold 579 tiles of size $7\times11$? They would cover 44,583 of its 44,588 unit squares. **Yes.** The place to start is the [drawing on page 1](prefix-sweeps.pdf). The tops of the moving stacks trace the line on page 5. Its five marked contacts account for every empty square.

## Try the five integers

Run in the directory containing this file with Python 3.10 or newer. Arguments are pallet width, pallet height, the two tile sides and the requested count. An index starts at zero. Coordinates are returned in the original units, even if the sides have a common divisor.

~~~sh
python3 -B prefix_sweeps.py 314 142 7 11 579 --index 578
python3 -B prefix_sweeps.py 8574 8529 49 52 28700
python3 -B prefix_sweeps.py 331475 294176 143 175 3896583 --index 3896582
python3 -B prefix_sweeps.py 7300 7294 49 51 21307
~~~

The first answer ends with a tile of width 7 and height 11 at $(307,131)$. The second request fails by one. The third succeeds, with the last tile at $(217900,284583)$. The fourth prints **UNKNOWN** with bounds 21,306 and 21,307. This last answer describes the scope of this test. It has no negative implication for the larger count. A different proof can decide an instance where this reader stops.

| Pallet | Tile | Exact maximum | Why the next tile fails |
|---|---|---:|---|
| $314\times142$ | $7\times11$ | 579 | Area |
| $8574\times8529$ | $49\times52$ | 28,699 | Twelve disjoint octagons need 24,048 units where 23,384 are available |
| $141783\times141639$ | $148\times151$ | 898,603 | Overlaps force additional empty regions |
| $423723\times423471$ | $259\times265$ | 2,614,327 | A bound from diamonds centered on large boxes |
| $331475\times294176$ | $143\times175$ | 3,896,583 | Area |

The [sweep proof](prefix-sweeps.pdf) derives these upper bounds for all packings. The [nine-grid construction](below-area.pdf) supplies the lower bound in each middle row. In the last row two smaller sweeps fit in a recursive cut, with runs specified by their multiplicities. The [reader](prefix_sweeps.py) uses prefix counts and binary search to select the part containing the requested tile.

## Which inputs are covered?

Divide the tile sides by their greatest common divisor and divide the walls by the same number, rounding the wall quotients down. Call the resulting pallet $W\times H$ and the reduced tile $a\times b$. Rounding is exact for this decision because integral tile sizes allow rounding down all lower-left corners while preserving each separating inequality. Scale a constructed packing back up to return to the original pallet.

Write $WH=Nab+t$ with $0\le t<ab$. Here $N$ is the most tiles that area allows. Suppose $a,b\ge3$, $N>0$, $1\le t\le\min(a,b)-2$, and for some order of the lengths

$$
W\equiv\eta\pmod a,\qquad H\equiv-\theta\pmod b,\qquad
\eta,\theta\in\{-1,1\}.
$$

Let $p+1$ and $q+1$ count nonnegative solutions of $ai+bj=W$ and $ai+bj=H$, respectively. Each count must be positive to reach $N$. The numbers $h,\ell$ are the positive short steps with $|bh-a\ell|=1$, $2h<a$ and $2\ell<b$. The integer

$$
m=\lfloor th/a\rfloor=\lfloor t\ell/b\rfloor
$$

counts full turns made by the short modular step. This number can be much smaller than the number $t$ of vacant unit squares. In the first example $p=3$, $q=1$, $h=2$, $\ell=3$ and $m=1$. The sweep heights are $13,4,6,8,10,1,3,5,7,9,0$ in the auxiliary coordinates. For the final example $p=12$, $q=11$ and $m=11$, so the sufficient product bound below holds with equality.

* If one of $p,q$ vanishes or $\max(p,q)\ge2m+2$, the two tests for missing vacancy levels decide the area count in polynomial bit time.
* Every solution at $N$ satisfies $m\le2pq+\max(p,q)+2\min(p,q)$. If $p,q\ge3$, then $pq\ge11(m+1)$ suffices. The two inequalities leave a range where further arguments are needed.
* The papers prove that the decision at $N$ is fixed-parameter tractable in $m$. A yes certificate uses $O((m+1)^2L)$ bits where $L$ counts the input bits. This follows by combining sweeps and [diagonal packets](diagonal-packets.pdf). If $p,q\ge1$, [at most nine grids](below-area.md) attain at least $N-1$ and the same conclusions hold for all requested counts.
* At $t=\min(a,b)-1$ the vacancy pattern can have another support. The reader checks this case separately and can use an [aligned ring](aligned_gaps.py). A failed test of one support does not exclude the other.

The program implements the direct tests, including [short strips](short-strips.md), and returns bounds when none suffices. The fixed-parameter existence proof also uses a search over packet arrangements. That search is separate from this quick reader. The number $m$ itself can be exponential in $L$.

## A 41-bit packing

A packet describes a square array of slots. It puts one orientation on the diagonal and the other orientation off it. The shift of one unit between the two grid sizes leaves one vacant square at each step of the diagonal. This can encode quadratically many slots and still allow direct access to any tile.

~~~sh
python3 -B diagonal_packets.py 136 139 9 7 300 00000000000000000000000001000000000000101 --index 299
~~~

~~~python
from diagonal_packets import Board, Packet, read, verify

args = 136, 139, 9, 7, 300
word = Board(*args[:4]).encode([Packet(0, 0, 1, 1, 5)])
assert len(word) == 41 and verify(*args, word)
assert read(*args, word).tile(299) == (129, 130, 7, 9)
assert not verify(*args[:4], 301, word)
assert not verify(*args, word + "0")

k = 2**1024 + 1
a, b, j = 4*k + 1, 3*k + 1, 2*k + 1
W, H, n = 3*a*j + 1, 4*b*j - 1, 12*j*j
word = Board(W, H, a, b).encode([Packet(0, 0, 1, 1, j)])
packing = read(W, H, a, b, n, word)
for index in (0, n//2, n-1):
    x, y, w, h = packing.tile(index)
    assert 0 <= x <= W-w and 0 <= y <= H-h
    assert (w, h) in ((a, b), (b, a))
~~~

There are only four vacancies in the small example. In the second example both reduced walls, both tile sides, the number of vacancies and the tile count are exponential in the input length. The program tests whole envelopes, computes capacities exactly and uses quotient and remainder to find the slot containing an index. The [packet proof](diagonal-packets.pdf) also explains how to combine multiple packets and when such a description is complete. The word reader covers the packet branch. Read a separate ring using [the aligned reader](aligned_gaps.py).

## When the inverse is near one half

The [inverse theorem](inverse-half.pdf) extends the [odd-length decision](diagonal-arrays.pdf) to more aspect ratios. For $\eta=\theta=1$ in the strict range above, write $U=b^{-1}\bmod a$, $Z=(bU-1)/a$. If $0<t(2U-a)<a$ and $0<t(2Z-b)<b$, [the reader](half_reader.py) computes the exact maximum, even if a wall has just one filling sum. The opposite displacements have [partial tests](other_side.py). In that code `decision` concerns $N$, `n` is a constructed count when available, and `optimum` is present only when a matching upper and lower bound have been proved.

~~~python
from half_reader import Pallet, length_parameters

a, b, t = 13, 31, 4
for p in (0, 1):
    W, H = length_parameters(a, b, t, p, p)
    reader = Pallet(W, H, a, b)
    assert reader.capacity == W*H//(a*b) - (1-p)
    assert reader.fits(reader.capacity)
    assert not reader.fits(reader.capacity+1)
~~~

## Reproduce the checks

Use assertions for the audit scripts. They compare indexed selection to literal layouts where possible, test both wall orders, try invalid words and use very large binary indices. The checks of finitely many boards are separate from the proofs for infinite families.

~~~sh
python3 -B -m unittest -v test_prefix_sweeps test_packing_readers test_other_side
python3 -B audit_prefix_sweeps.py
python3 -B audit_diamond_walls.py
python3 -B audit_diagonal_packets.py
python3 -B audit_below_area.py
python3 -B verify_short_strips.py
python3 -B audit_half.py
python3 -B audit_other.py
python3 -B check_boundary.py
python3 -B check_extremes.py
~~~

The sweep audit compared 646,595 indices and checked 92,690 physical grids in 1,574 layouts. It also exercised 7,128 ties and 936 large indices. The diamond audit includes a counterexample to applying the leading bound for $m$ to the number of large boxes itself.

### Replay the Lean readers

Run the following from this directory with the [Lean dependencies](lean/README.md) available. Use a new temporary directory. The second Python program appends evaluation commands and rejection checks to a temporary copy of the verified Lean source. It leaves the source untouched.

~~~sh
set -e
out=$(mktemp -d)
python3 -B audit_union_lean.py prepare "$out/UnionReplay.lean"
(
  cd lean
  lake build
  lake env lean -j1 -DwarningAsError=true "$PWD/DiagonalPacket.lean" > "$out/axioms.log"
  lake env lean -j1 -DwarningAsError=true "$PWD/DiagonalReplay.lean" > "$out/positions.log"
  lake env lean -j1 -DwarningAsError=true "$out/UnionReplay.lean" > "$out/union.log"
)
python3 -B audit_diagonal_lean.py "$out/axioms.log" "$out/positions.log"
python3 -B audit_union_lean.py check "$out/union.log"
~~~

The one-packet replay matched 1,332 indexed positions against the binary reader. The union replay checked 12,999 tiles on 13 complete inputs and 54 addresses on six larger ones. Its $681\times688$ example merged 81 envelopes into 29 and matched all 2,120 rectangles as a set. The two readers were also exercised on counts up to 4,102 bits.

[Lean scope](lean/README.md#packets-and-their-unions) · [Papers and source archives](README.md#packing-the-last-tile) · [Prior work and status](prior-work.md#december-31-comparison)
