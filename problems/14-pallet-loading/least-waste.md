# How much waste can a change of scale remove?

[Illustrated paper](least-waste.pdf) · [TeX](least-waste.tex) · [Single-file source bundle](least-waste-arxiv.tar.gz) · [Python verifier](least_waste.py) · [Lean scope](least-lean.md)

Place 24 tiles measuring $14\times19$ in a square of side 80. The empty center measures $4\times4$. Change the tile to $3\times4$ and the wall to 17. The empty center shrinks to a single unit.

[![Twenty-four tiles in four groups of six on each of two boards. The central gap has area 16 on the first board and 1 on the second.](least-wheel.svg)](least-waste.pdf)

**Why can we switch boards?** On either wall any four lengths fit. Five fit exactly when at most two are long. Six never fit. This agreement for every pair of counts is the *fitting profile*. A change preserving both wall profiles works on every packing, even when no regular pattern is visible.

For example, a tile beginning at horizontal coordinate $x$ on the smaller board moves to the maximum of $14i+19j$ over $3i+4j\le x$, with $i,j$ nonnegative integers. If a second tile was at least three units farther right, the maximum for its new position is at least fourteen units farther right. The other length and vertical coordinates work the same way. Thus every separating direction survives. For a grid of touching tiles we move its origin once and use the new lengths throughout.

## Replay the example

From this directory with Python 3.10 or later, run

~~~sh
python3 -B least_waste.py 80 80 14 19 24 --word least-wheel.hex
~~~

The file stores 92 data bits and four zero padding bits. The verifier reconstructs four grids and checks their footprints, orientations and total count on the original pallet. The same bytes work for the two cases below, even though the larger count has 8,194 binary digits.

~~~python
from collections import Counter
from pathlib import Path
import least_waste as lw
import waste_kernel as wk

word = bytes.fromhex(Path("least-wheel.hex").read_text("ascii"))
for h, m in ((3, 5), (2**4096, 2**4096)):
    X = lw.family(h, m)
    task = lw.reduce(*X)
    assert X.waste == (m - 1)**2 and task.center.waste == 1
    stats = Counter()
    grids = lw.decode(*X, word, stats)
    assert len(grids) == 4 and stats["data bits"] == 92
    assert wk.check_grids(X, grids)
    assert not lw.verify(*X, word[:-1])
    print(X.n.bit_length(), X.waste.bit_length(), task.center.waste)
~~~

The first two columns are bit lengths of the count and the original waste. The last is the value of the least waste. These squares already have a four-grid construction. The example shows how a general verifier can use a much smaller parameter. No claim of shortest encoding is intended.

## What the theorems give

* **One representative for every count.** When both orientations fit, the classical minimum size instance minimizes the number of unused integer area units for every feasible count. Call this minimum $\kappa$. The arithmetic uses the endpoints of an interval of slopes and integer divisions. It runs in polynomial bit time without listing all fitting pairs. If at most one orientation fits, a grid count decides the request directly.
* **A check on all five integers.** The [quasilinear verifier](quasilinear.md) applied to this representative uses $O((\kappa+1)\log(\kappa+2))$ auxiliary bits. The reduction needs no bits from the prover. Verification is polynomial in the combined input and word length. The exact search can be expensive. Rejection of one word leaves other words possible.
* **An arithmetic upper bound.** Five quotients determine the best rounded area bound over the whole equivalence class. They can eliminate a request, and passing them alone does not prove a packing. A separate test allows changes that preserve feasibility in just one direction.

For instance, 21 tiles of size $4\times5$ have exactly the area of a $14\times30$ board. An equivalent $17\times37$ board with $5\times6$ tiles is one unit short. Hence the original holds at most 20. A strip of six upright tiles next to two columns of seven rotated tiles attains 20.

~~~python
import least_waste as lw

r = lw.reduce(14, 30, 4, 5, 21)
bound, witness = r.minimum_floor()
assert bound == 20 and witness == (17, 37, 5, 6, 21)
assert r.negative().waste == -1
s = r.small_ratio(10**6)
assert 10**6 * max(s.W, s.H) < s.a*s.b
~~~

## Where compression still fails

For $k\ge2$, take $a=3k+1$, $b=4k+1$, $W=3kb+1$, $H=4ka-1$ and $n=12k^2$. This count fits and is optimal. **Even the least waste is $k-1$**, exponential in the input length along $k=2^j$.

In every such packing, suitably chosen horizontal and vertical lines have exactly one vacant intersection in each row and column of a $(k-1)\times(k-1)$ array. This persists on boards whose fitting pairs are subsets of the original pairs if they still pack the tiles. The vacancy matrix has full rank over any field. Even arbitrary sums of products of a horizontal and a vertical function require at least $k-1$ terms. A description that couples the two indices can be short, as the construction in the paper shows.

[TOPP 55](https://topp.openproblem.net/p55) therefore remains open. See the [research handoff](HANDOFF.md) for the precise gap, [comparison with prior work](prior-work.md) for attribution and [independent checks](verification.md) for the scripts.
