# When one more tile needs a whole crossing

[Illustrated proof](crossing-ranks.pdf) · [TeX](crossing-ranks.tex) · [Source bundle](crossing-ranks-arxiv.tar.gz) · [Reader](crossing_ranks.py) · [Replay](verify_crossing_pairs.py)

Two pallets have the same area bound of 145. One attains it. The other is short by exactly one tile.

| Pallet | Tile | Area remaining after 145 | Maximum |
|---|---|---|---|
| 448 × 160 | 17 × 29 | 195 | **145** |
| 457 × 162 | 17 × 30 | 84 | **144** |

[Figure 1](crossing-ranks.pdf#page=2) shows both packings at the same scale. The unused area is smaller for the second request. Yet that arrangement would need three groups of five positions in an array with two rows of capacity nine. Neither row could accept a second group. The proof derives these groups from **every** packing of 145, even if the tiles can all move.

## Try the two pallets

Use Python 3.10 or newer from this directory. All dependencies are in the repository or the standard library.

~~~sh
python3 -B verify_crossing_pairs.py
~~~

The [replay](verify_crossing_pairs.py) checks both optima and the sampled columns in Figure 3. It also checks a board where two overlaps fit inside the same tile, and tests the lift after multiplying lengths by a 1,301-bit common factor.

~~~python
from crossing_ranks import decide, optimum, solve

assert decide(448, 160, 17, 29, 145)
assert decide(457, 162, 17, 30, 145) is False
packing = solve(457, 162, 17, 30, 144)
assert packing.count == 144
print(packing.tile_at(143))

other = optimum(1178, 310, 23, 42)
assert other.count == 377 and other.removed == 1
~~~

The five inputs of `solve` are the original positive integers. A returned plan contains at least the requested number. Retain the first $n$ tiles if it contains more. A return of `False` proves exclusion. A return of `None` means that the available tests did not decide that input. The four-input function `optimum` returns a plan only when optimality is proved.

## When the test applies

Divide the tile sides by their common divisor and round the scaled walls down. Use $a<b$ for the coprime sides, $W,H$ for the walls and $N$ for the count at the modular upper bound. Both walls must have unique fillings. This means that each admits exactly one pair of nonnegative coefficients in an expression as a sum of $a$ and $b$. Either order of the walls may be used.

The [exact hypotheses](crossing-ranks.pdf#page=2) specify a common sign $s=\pm1$ and positive remainders $D,F<a$ with $D+F<b$. Write $W=Qb+sD=qb+ua$ and $H=(m+\beta)b+sF$. The height filling must have $\beta$ long sides and the remaining height must split into $m$ equal groups of size $b+s\ell$, where $\ell$ is the least nonnegative residue of $-sb$ modulo $a$. Thus $F=m\ell$. The request $N=(WH-DF)/(ab)$ must be integral. The [positive-side extension](crossing-ranks.pdf#page=14) also allows $D\ge a$ in specified cases.

- [Theorem 2.1](crossing-ranks.pdf#page=4) characterizes equality at $N$ by integer arrays. It extracts the arrays from full columns and special rows and reconstructs physical grids in the other direction. The arrays can themselves be exponential in the input bit length.
- [Theorem 1.2](crossing-ranks.pdf#page=3) gives two polynomial bit-time tests. The first uses the rounding condition $g\mu<\ell$ defined in the paper and gives the full optimum whenever $\Delta\le m$, in particular for $\beta\le m$. The second gives the full optimum for $\beta=2$ under the original hypotheses, without the rounding condition.
- [A stack of overlaps](crossing-ranks.pdf#page=11) can be covered by removing one tile. For the first test, when the capacity requirement misses by $\Delta>0$, at most $\lceil\Delta/m\rceil$ removals suffice. For larger shortages the proof leaves a range of counts.

## A large example without expansion

For $r\ge2$ take $a=15r+1$ or $a=15r+6$ and $b=2a-5$. The two pairs of walls in [Corollary 7.1](crossing-ranks.pdf#page=14) both lie below the tile area $ab$. The first optimum is $96r^2+44r+5$. The second is one less. The program computes coordinates in the original units.

~~~python
from crossing_ranks import optimum

r = 2**80
for a in (15*r + 1, 15*r + 6):
    b = 2*a - 5
    W = (12*r + 3)*b + 30*r - a
    H = (4*r + 1)*b + 10*r + 5
    plan = optimum(W, H, a, b)
    assert plan.count == 96*r*r + 44*r + 5 - (a % 15 == 6)
    x, y, w, h, cols, rows = plan.tile_at(plan.count - 1)
    assert cols == rows == 1 and sorted((w, h)) == [a, b]
    assert 0 <= x <= W-w and 0 <= y <= H-h
~~~

Access uses integer floor sums and binary search. The reader stores the inputs, a constant number of parameters and, for the two-row test, a bounded list of distinct summands. It does not loop through all the rectangles or the entries in an exponentially large matrix. The two families leave the unrestricted [TOPP 55](https://topp.openproblem.net/p55) question open.

## Additional checks

~~~sh
python3 -B verify_crossing_pairs.py --large-remainders
python3 -B audit_crossing_ranks.py
python3 -B audit_rank_deletions.py
~~~

The [rank audit](audit_crossing_ranks.py) includes 1,049 small direct searches, 12,737 comparisons with literal sums of allowed integers and 7,769 tests of the packet criterion with a positive wrap count. The [deletion audit](audit_rank_deletions.py) checks 2,788 layouts from the packet construction and 200 additional middle-column deletions in the two-row method. The positive-side replay physically checks 800 larger-remainder packings. These are finite checks of the reader. The general proofs are in the paper.

[All papers and source archives](PAPERS.md) · [Related work](prior-work.md)
