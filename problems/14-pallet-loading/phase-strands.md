# Where can two rows switch places?

[Illustrated proof](phase-strands.pdf) · [Try the rows](https://nazeeh111.github.io/research/pallet-loading/#exchange-rows) · [212 bits](exchange-212.bits) · [Lean scope](lean/README.md#orders-and-vertical-cuts) · [TeX](phase-strands.tex) · [Source bundle](phase-strands-arxiv.tar.gz)

A 49 by 12 pallet has room for sixteen 5 by 7 rectangles. Leave a 1 by 7 gap at the upper left and a 3 by 7 gap at the lower right. These gaps force the two rows to change places. One row starts at 0 with widths 7. The other starts at 1 with widths 5. Their first common end is **21**, the only place they can switch before the right gap.

At width 14 the switch is impossible. **Four tiles still fit** if the empty space can move. Place two tiles of width 7 along the bottom and two of width 5 along the top. This distinction matters for [TOPP 55](https://topp.openproblem.net/p55), where only the pallet, tile dimensions and requested count are supplied.

Run these examples from this directory with Python 3.10 or newer.

~~~sh
python3 -B exchange_strands.py
python3 -B verify_strand_examples.py
~~~

The [first program](exchange_strands.py) checks the same **212 auxiliary bits** at four scales. For odd $a\ge5$ take $b=a+2$, width $b^2$ and height $a+b$. The two gaps have height $b$, with their widths and corners unchanged. The switch is at $b(a+1)/2$. The largest run takes $a=2^{4096}+1$ and reconstructs four rectangular grids for a 4,098-bit tile count. The fixed gaps are part of the input to this particular reader. The [second program](verify_strand_examples.py) checks the physical placements, including exact-cover counts of one and zero for the two small boards **with** those gaps.

## What a short record can omit

After common scaling, let $W,H$ be the pallet sides, $a\le b$ the coprime tile sides and $P=ab$. A *phase* is the starting horizontal coordinate of a tile modulo its width. A vertical line sees two lists of phases, one per orientation, interleaved in order of increasing height.

The [first theorem](phase-strands.pdf#page=3) uses $t$ rectangular holes of given sizes. Either coordinate of any hole can be fixed or free. At a cut between columns, continuing tiles and holes separate the line into gaps. A *transfer* occurs in a gap if no hole opens or closes there and the counts of the two tile orientations change. Let $e$ be a bound on the total number of such gaps over all cuts.

With $D=1+t+e$, **$O(D\log(D+1))$ extra bits suffice** to certify a tiling with at most $e$ transfers. An accepted word gives $O(D^3)$ rectangular grids. The verifier uses time polynomial in the combined lengths of the instance and word. It never lists every tile of a large grid.

1. Match continuing tiles across a cut. Where counts stay the same, match the two lists in order within each orientation. Group tiles with the same history, splitting also at the boundaries of edits that involve an empty list.
2. The record gives ranks, births and deaths. Height equations recover admissible positive group sizes. Two ordered sets of residue indices and bounded differences in period counts let the verifier choose positions for moving holes and transfer cuts.
3. A pair of groups can exchange order only when both can end tiles at the same cut. The verifier propagates forced comparisons from both ends of each strip using residues. It checks consistency at the endpoints and realizes the orders with at most one change per pair inside a strip.

Every transfer needs height at least $P$, so $e=0$ suffices if $H<P$. Either board orientation may be used. In general, a transfer uses at least $b$ tiles of height $a$ on one side. Counting each such tile at most twice gives $e\le\lfloor 2n/b\rfloor$. [Theorem 7.1](phase-strands.pdf#page=19) gives a separate bound independent of the width. With $q=\lfloor H/P\rfloor$, $R=2q+4t+2$, $T=2R+1$ and $M=2t+2$, one may take

$$
e=2tq+(2t+1)\left\lfloor\frac{H((T+1)M-1)}{P}\right\rfloor.
$$

The same argument allows a gap of at least $(T+1)P+1$ between successive vertical input lines to be shortened by $P$, adjusting the widths of any crossing holes. [Section 7](phase-strands.pdf#page=19) proves equivalence by joining the endpoint columns.

## Run the five-input verifier

In the original problem the allowed waste is $K=WH-nP$. A negative value precludes a packing. Otherwise use $K$ movable unit holes. The caller supplies only the five integers and a string of bits. The reader checks the length before allocating a vacancy list and scales its output back to the original dimensions.

~~~python
from movable_strands import Spec, encode, read_pallet, verify_pallet
from phase_strands import Layout
from waste_kernel import Grid, Instance, check_grids

z = Instance(5, 5, 2, 3, 4)
grids = (Grid(0, 0, 3, 2, 1, 1), Grid(0, 2, 2, 3, 1, 1),
         Grid(2, 3, 3, 2, 1, 1), Grid(3, 0, 2, 3, 1, 1))
word = encode(z, [Spec(1, 1)], Layout(grids, ((2, 2, 1, 1),)))
for g in (1, 2**4096 + 7):
    original = Instance(6*g - 1, 5*g + g//2, 3*g, 2*g, 4)
    assert verify_pallet(*original, word, max_edits=0)
    assert check_grids(original, read_pallet(*original, word))
    assert not verify_pallet(*original[:4], 5, word)
~~~

Here the empty cell is free to move. The [moving-hole reader](movable_strands.py) also accepts `Spec(width, height, x=None, y=None)` on a normalized board, with either lower coordinate optional. The encoder starts with a supplied layout. It can search for small arithmetic data. This search is absent from verification. A rejected word rules out only that proposal.

## Fixed horizontal positions

For a 12 by 5 board leave the last row empty. The following 43-bit word gives one grid with four columns and two rows.

~~~python
from short_strands import Hole, Instance, read, verify

z = Instance(12, 5, 2, 3, 8)
holes = [Hole(0, 12, 1, 4)]
bits = "1010000000000010000000001000000101000101011"
assert verify(z, [], holes, bits, max_edits=0)
print(read(z, [], holes, bits))
~~~

In [short_strands.py](short_strands.py), `Hole(left, right, height, y=None)` has horizontal interval $[\mathrm{left},\mathrm{right})$. A missing $y$ lets the reader choose the lower side. The event list contains horizontal coordinates. The reader adds both walls and every hole side. Only these events can carry transfers. For a layout with other transfers, `extract` returns the extra coordinates as well as the hole list and the bits. The moving-hole reader includes the information for finding those extra coordinates in its own word.

The fixed-coordinate word begins with two Elias gamma codes for $e+1$ and the number of tile groups plus one. The remaining fields specify group orientations, lifetime endpoints and insertion ranks, the two insertion ranks of each hole, the number of edits at each event, and both ends of the edited intervals on each face in each list. Empty edited intervals also need their boundary ranks. The last fields supply the small arithmetic certificate from Section 4. Use `bit_bound` to bound the length and `read` to obtain the checked geometry. Solving from the groups alone would discard the event constraints.

## Decision and limits

[Theorem 1.3](phase-strands.pdf#page=3) gives deterministic time $L^{O(1)}+2^{O((K+1)^{3/2})}$ in bit operations, where $L$ is input length. The example with many distinct states is a lower bound for a particular column search. It imposes no lower bound on other algorithms. [Theorem 6.4](phase-strands.pdf#page=16) refines the search on the reduced board to $2^{O(K+(H/b)\log(2+b/a))}$ after the polynomial-time reduction. If $H/P$ is bounded, this term is $2^{O(K)}$.

~~~python
from sample_columns import decide, solve

assert decide(5, 5, 2, 3, 4)
assert not decide(5, 5, 2, 3, 5)
samples, tiles = solve(5, 5, 2, 3, 4)
assert samples == [-1, 1, 3, 5] and len(tiles) == 4
~~~

The [sampled search](sample_columns.py) is intended for small reduced boards. Columns $-1$ and $W$ are empty sentinels. Neighboring samples are at most $a$ apart. Every tile meeting the intervening columns meets at least one endpoint, so the search checks both overlap and cost locally.

[Proposition 8.1](phase-strands.pdf#page=22) shows why counting holes can still be expensive. With both walls below $P$ there are instances in which every optimum has exponentially many isolated vacancies in the input length. A 316 by 319 board with 300 tiles of size 16 by 21 already needs four separate holes. The family has a short indexed construction. A lower bound for one vacancy representation cannot exclude other certificates.

## Independent checks

~~~sh
python3 -B -m unittest -v test_short_strands test_movable_strands
python3 -B audit_strands.py
python3 -B audit_phase_runs.py
python3 -B audit_sample_columns.py
python3 -B audit_first_cuts.py
python3 -B audit_channel_joins.py
python3 -B audit_channel_edges.py
python3 -B audit_channel_orders.py
~~~

- [Direct interleaving](audit_strands.py) compares the compressed order calculation with a literal column search. The [fixed-coordinate tests](test_short_strands.py) and [moving-coordinate tests](test_movable_strands.py) include rejection, clipping, lifting and physical transfer counts.
- [Phase runs](audit_phase_runs.py) checks 4,372 minimum costs on short words. The [sampled search audit](audit_sample_columns.py) compares 112 positive and 21 negative decisions with a separate exact search. [First cuts](audit_first_cuts.py) checks 217 reduced inputs and enumerates the two smallest state-count examples.
- The [joining audit](audit_channel_joins.py) constructs 1,577 joins using [join_channels.py](join_channels.py). The [boundary audit](audit_channel_edges.py) checks 144 complete boards. The [order audit](audit_channel_orders.py) covers 44,060,025 ordered pairs of states in small cases.

For the [Lean part](lean/README.md#orders-and-vertical-cuts), build from the Lean directory, then run `python3 -B audit_strand_lean.py` here with Lake on the path. The numerical comparison covers 6,236 cases. The Lean proofs start at local cut descriptions and comparison graphs. The geometric reduction and the complexity analysis are proved in the paper.

[Quadratic bound in the waste](marked-lines.md) · [Paper index](PAPERS.md) · [Status and earlier work](prior-work.md)
