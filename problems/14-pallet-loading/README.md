# 14 · Binary pallet loading

**[TOPP 55](https://topp.openproblem.net/p55) remains open.** Can every feasible pallet loading be certified in space and verified in time polynomial in the binary input length? The five positive integers give the pallet, one tile size and the requested count. Tiles may turn through a right angle and move freely with disjoint interiors. The count alone can be too large to list every position.

[Research handoff](HANDOFF.md) · [Illustrated proof](least-waste.pdf) · [General certificate bound](quasilinear.pdf) · [Verification](verification.md) · [Paper index](PAPERS.md)

## What changes when a gap shrinks?

Both squares below hold **24 tiles**. On either wall, any four lengths fit. Five fit if at most two are long. Six never fit. That agreement lets us move *every* packing between the two sets of dimensions. The unused area drops from sixteen units to one.

[![Four grids of six tiles on each of two square pallets. The central gap shrinks from four by four to one by one.](least-wheel.svg)](least-waste.md)

[Replay the same 92 bits](least-waste.md) on the pictured boards and on a request whose count has 8,194 binary digits. The verifier checks the grids against the five original numbers.

## The bound and the gap

Write $L$ for the total input length. When both orientations fit, let $\kappa$ be the least unused area, in integer units, among all changes of dimensions preserving both sets of fitting pairs. If at most one orientation fits, an ordinary grid count decides the request.

| Proven result | Limitation |
|---|---|
| [Least waste](least-waste.pdf) computes a single representative in polynomial bit time. It minimizes waste simultaneously for every feasible count. | [Theorem 1.2](least-waste.pdf#page=2) gives optimal packings with $\kappa=k-1$ on inputs of length $O(\log k)$. |
| [The general verifier](quasilinear.md) needs only $O((\kappa+1)\log(\kappa+2))$ auxiliary bits after that reduction. It runs in polynomial time in $L$ plus the word length. | This proves membership in NP on families with $\kappa$ polynomial in $L$. The unrestricted length bound is missing. |
| [Sampling the vacancies](least-waste.pdf#page=8) gives exponential lower bounds for exact covers by Cartesian products and for sums of terms $f_i(x)g_i(y)$. | Short rules coupling the two coordinates remain possible. These lower bounds do not separate the problem from NP. |

[Lean 4](least-lean.md) checks the minimum for feasible requests, grid transfer and a different complete verifier with a larger bound and potentially exponential completion time. The efficient bound is a written proof. [Prior work](prior-work.md) records the external literature and public proof checks.

## Reproduce two certificates

From this directory with Python 3.10 or later, run

~~~sh
python3 -B least_waste.py 80 80 14 19 24 --word least-wheel.hex
python3 -B quasilinear.py 20101 20302 100 101 40405 --word elongated-327.hex
~~~

The second command checks 40,405 tiles in eleven grids from 327 data bits. [See the three verification cases](quasilinear.md) or [explore the geometric examples](https://nazeeh111.github.io/research/pallet-loading/).

<details>
<summary>Worked examples, from twelve observed tiles to an 8,198-bit count</summary>

## Can twelve tiles certify thirty-one?

**Yes.** On the left, two columns locate ten rectangles. A short row through the vacant square locates two more. Every removed cell can now reach the outside. The verifier can [tile the rest](uniform-stairs.md), even if it finds a different completion.

[![A 17 by 11 pallet. Two vertical lines select ten tiles. A horizontal line through the vacancy selects two more. The completed packing has 31 tiles.](marked-example.svg)](marked-lines.md)

[Replay the 132 data bits](marked-lines.md) · [Inspect the Lean proof](lean/marked-sweep.md) · [Read the proof](marked-lines.pdf) · [Try a forced row exchange](https://nazeeh111.github.io/research/pallet-loading/#exchange-rows) · [See all papers and source archives](PAPERS.md)

**How general is this method?** Divide by the tile gcd and round the scaled walls down. Let $K$ be the area left after subtracting the requested tiles. [Marked lines](marked-lines.pdf) give $O((K+1)^2)$ bits in general. The [quasilinear bound](quasilinear.pdf) improves this to $O((K+1)\log(K+2))$.

A [second method](phase-strands.md) skips whole intervals between vertical cuts. When a scaled wall is shorter than the scaled tile area it needs only $O((K+1)\log(K+2))$ extra bits. With no restriction on the walls, a separate column search gives a decision in $L^{O(1)}+2^{O((K+1)^{3/2})}$ bit operations, where $L$ is input length.

## When does one empty square fit?

With $3\times4$ tiles, a width of 649 leaves room by area for just one vacant square at either height below. The columns give different answers.

| Height | Count tested | Result |
|---:|---:|---|
| 25 | 1,352 | Fits. The ten bits `0100000101` tell the verifier how to place the vacancy. |
| 13 | 703 | Impossible. The forced stacks would need height 25. |

[See why the ten bits suffice](vacancy-columns.md) · [Move the vacancy](https://nazeeh111.github.io/research/pallet-loading/#vacancy-word) · [Read the paper](vacancy-columns.pdf) · [Check the word](clean_columns.py)

When the pallet is sufficiently wide and some horizontal vacancy residue is absent for each tile length, [the arithmetic test](vacancy-columns.md#what-the-test-covers) uses $O(K\log(K+2))$ bits. It requires no vertical vacancy coordinates. This applies in particular for positive waste below the smaller coprime tile length.

Two openings in a strip can be [joined without scanning the strip](single-spare.md) under a condition on the height, with the two opening ranks specified. A [separate reader](bit-probes.md) gives direct access to a path label with more than 442 quintillion syllables.

Three related results explain how a verifier can recover information omitted from a packing. A [four-sided window](four-sides.md) needs only logical conditions on pairs of order choices. [Two plane graphs](reading-transport.md) record the effect of walks between boundary and vacancy corners. [An explicit tiling algorithm](boundary-labels.md) handles a single rectangular hole for the stated tile and hole dimensions.

## How short can a packing proof be?

**The same 61 bits certify an optimum of 300 tiles and one whose tile count has 8,198 binary digits.** The five inputs give the dimensions and the target. The certificate tells a verifier how to recover the layout. On this family, it can find the last tile directly.

[Read the illustrated paper](forced-crossings.pdf) · [Check the 61 bits](replay-crossings.md) · [Try the reader](https://nazeeh111.github.io/research/pallet-loading/#sixty-one) · [Build a packing in ten steps](https://nazeeh111.github.io/research/pallet-loading/#sweep) · [Browse the papers by topic](PAPERS.md)

[![300 tiles on a 136 by 139 pallet. A 29 by 29 detail shows one of four vacant unit squares.](packet-example.svg)](replay-crossings.md)

The pallet above holds 300 copies of a $9\times7$ rectangle. Four unit squares remain, so a 301st tile is impossible. Each dot marks a single gap. The [reader](run_packets.py) uses the [same word](diagonal-61.bits) at every scale in Example 5.3.

Run from the repository root with Python 3.10 or newer and the standard library.

~~~sh
python3 -B problems/14-pallet-loading/verify_61.py
~~~

The program paints all 300 tiles, prints the four vacant positions and checks the first, middle and last tiles of the much larger packing. [See the expected output and proof](replay-crossings.md#run-the-example).

</details>

<details>
<summary>Case guide and earlier proofs, including the width and height tests</summary>

## What the new results cover

| Question | Best place to start |
|---|---|
| How can a verifier recover boxes it never received? | [Forced crossings](forced-crossings.pdf#page=5) reconstructs their positions from two ordered lists. Under the signed unit-residue conditions, $O(M\log(M+2))$ extra bits suffice at the area bound, where $M$ measures the number of ways to fill the walls. [Precise scope](replay-crossings.md#scope-of-the-result) |
| What if neither wall has a special residue? | [Uniform thresholds](threshold.md) decide every request below the area floor once both reduced walls reach $2\,000\,000$ times the reduced tile area. The paper also decides the last tile for a range of large remainders. |
| Can a sharp exclusion be checked directly? | [A lattice inequality](mesh-bound.md) and eight grids prove an exact maximum of **164,777,283,824,107,527** tiles on one pallet. |
| Which statements are formal? | [Lean 4](lean/README.md#recovering-omitted-boxes) checks the local crossing criterion, ranks, clipped orders and digit search. [Physical panels](lean/README.md#packets-and-their-unions) give a packing in the original model. The end-to-end bit bound is in the paper. |

[All proofs and source archives](PAPERS.md) · [Verification commands](verification.md) · [Prior work](prior-work.md) · [Remaining obstruction](#the-remaining-question)

## Why one exclusion can miss an optimum

A $22\times22$ pallet has room for at most 24 tiles of size $4\times5$. At that count four cells must stay empty. Mark the remainders of their column and row numbers after division by 4, starting at zero. Two choices give the same numerical waste bound.

[![Twenty-four tiles surround a central two-by-two gap. Of the two tied choices of residues modulo four, the packing uses 2 and 3.](pinwheel.svg)](return-levels.md)

The first choice fails the [return-level test](return-levels.pdf). The second works. The four empty cells have both coordinates in $\{10,11\}$, giving remainders 2 and 3. The drawing proves the lower bound. The area calculation proves optimality.

<details>
<summary>Why the first choice fails</summary>

Every full column meets two tall and three wide tiles because $22=2\cdot5+3\cdot4$ is the only filling. Under the first choice the five columns numbered 2 modulo 4 are full. Each tall tile is four columns wide and meets exactly one of the five, forcing 10 tall tiles. Modulo 5 the unique minimizing product puts the holes in columns numbered 0 or 1. The four columns numbered 2 modulo 5 are full. Each wide tile meets exactly one of these, forcing 12 wide tiles. That would give 22 tiles, contradicting the required 24.

</details>

[Check all 24 tiles](verify_ties.py) · [See when the test decides the original question](return-levels.md#what-the-tests-decide) · [Try the 61-bit reader](https://nazeeh111.github.io/research/pallet-loading/#sixty-one)

## Five squares left over

A pallet of size $314\times142$ holds exactly **579** tiles of size $7\times11$. That leaves five square units of waste. The [first two drawings](prefix-sweeps.pdf) show where the squares go and how a moving boundary determines the next strip. The same rule works when listing the strips would take exponential space.

[Check the five gaps](replay-sweeps.md) · [Read any tile](prefix_sweeps.py) · [See the proofs and sources](#packing-the-last-tile)

The [diagonal packet proof](diagonal-packets.pdf) gives a complete certificate at the area bound when the walls have specified unit residues and the remainder is positive and below both reduced tile sides. A [sweep or recursive cut](prefix-sweeps.pdf) handles instances with many ways of filling a wall. Together they give a polynomial-bit witness on the stated family when the number of full modular turns is polynomial in the input length. Both pallet dimensions and even the number of empty unit squares can still be exponential.

## When the positions of the gaps matter

How many $13\times15$ tiles fit in a $560\times569$ pallet? **Exactly 1,634**. That leaves ten empty unit squares. In any integral solution all ten have the same column residue modulo 13 and the same row residue modulo 15. The [diagonal-array theorem](diagonal-arrays.pdf) decides every count on an infinite family with this kind of constraint. Its proof includes a finite check of polynomial identities that hold for arbitrarily large boards.

[Read the criterion and reproduce it](replay-corners.md#from-necessary-conditions-to-an-exact-answer) · [Use the five-integer reader](diagonal_arrays.py) · [Run the proof check](verify_interpolation.py)

## One extra unit of width

A pallet of height 30 holds **64** tiles of size $7\times9$ at width 137 and **65** at width 138. The [interactive proof](https://nazeeh111.github.io/research/pallet-loading/#one-unit) lets you move and rotate a tile. Every legal integer position on the narrower board covers at least seven of the 454 marked cells. After rounding origins down, different tiles cannot share a cell, so 65 tiles would need at least 455 marks.

The ordinary counts follow from [the earlier short-strip theorem](pallet.pdf). The [new comparison](packet-rounds.pdf#page=21) asks how much each relaxation loses. Allowing fractional placements means giving each tile a nonnegative weight and keeping the total over each point at most one. A weaker test remembers only how many tiles start at each height and permits different horizontal arrangements from row to row.

| Information retained on the narrower board | Exact upper value |
|---|---:|
| A product of one row factor and one column factor | $65$ |
| Starting columns and the feasible totals on each vertical line | $65$ |
| Starting heights and the feasible totals on each horizontal line | $65-1/28$ |
| Complete fractional placements | $65-1/7$ |
| Ordinary placements | $64$ |

The same distinctions persist on families where the walls, tile sides and target can all be exponential in the input length. [Read the proof and replay the examples](replay-widths.md). A price that excludes one more tile can sometimes be given by just two products. A positive certificate instead describes an actual arrangement and proves all its separations.

## A complete bit certificate on one family

With tiles $19\times27\,438$, the exact maximum on $2\,860\,598\,462\,502\times411\,563$ is **2,258,328,796,832**. The [3,177-bit certificate](peak-26.bits) encodes 26 grids. Only 325 pairs of grid boxes need comparison, regardless of how many tiles they contain. A [separate upper proof](lean/peak-proof.md) excludes the next tile. Both directions hold for the full family in the [reader specification](peak-bits.md), including real translations, rotations, common scale factors and wall remainders.

[Lean decision theorem](lean/PeakDecision.lean) · [Replay the bits](lean/PeakReplay.lean) · [Construction](board-26.json) · [Larger parameter range](central-hits.pdf) · [Verification scope](lean/README.md#central-residues-and-a-single-bit-string)

## How much do four grids cost?

A $41\times41$ square holds **84** tiles of size $4\times5$. The best four rectangular grids hold **83**. The [78-bit word](corner-83.bits) certifies 83, and a [picture with eight grids](corner-grids.pdf) explains where the extra tile fits. [Lean](lean/README.md#the-four-grid-word) proves the four-grid verifier sound for real placements and complete for those grid certificates. The [sharp loss theorem](grid-growth.md) shows that limiting the layout to four grids can cost exponentially many tiles on larger boards.

[Compare the layouts](corner-grids.md) · [Replay the unrestricted tests](replay-corners.md) · [Inspect the two-trillion-tile example](https://nazeeh111.github.io/research/pallet-loading/#peak)

## Proofs and source archives

Each link in the first column opens the paper, followed by its LaTeX source and a source-only archive. The [guide to the width tests](replay-widths.md) distinguishes a packing, a bound and a request outside a reader's domain. For older results see [the case index](#earlier-results-by-case).

### Packing the last tile

[Check the examples](replay-sweeps.md) · [What Lean proves](lean/README.md#packets-and-their-unions)

| Paper and source | Result |
|---|---|
| [Least waste in a pallet loading equivalence class](least-waste.pdf) · [TeX](least-waste.tex) · [Archive](least-waste-arxiv.tar.gz) | Transfer a [92-bit word](least-waste.md) and see why exponential waste can survive every equivalent choice of lengths. |
| [A quasilinear certificate bound for binary pallet loading](quasilinear.pdf) · [TeX](quasilinear.tex) · [Archive](quasilinear-arxiv.tar.gz) | [One general verifier](quasilinear.md) combines [long columns](elongated.md) and [shared window orders](transport-assembly.md). |
| [Short tiling certificates for rectangles with holes](hole-ports.pdf) · [TeX](hole-ports.tex) · [Archive](hole-ports-arxiv.tar.gz) | [Record the openings](hole-ports.md) under the two-filling hypothesis with given horizontal positions. |
| [Polynomial grid certificates for rectangular tilings with holes](joint-heights.pdf) · [TeX](joint-heights.tex) · [Archive](joint-heights-arxiv.tar.gz) | [Polynomial grid lists](joint-heights.md) under conditions on the boundary labels. |
| [Equality in the partition relaxation for pallet loading](sharp-profiles.pdf) · [TeX](sharp-profiles.tex) · [Archive](sharp-profiles-arxiv.tar.gz) | [Test equality](sharp-profiles.md) with the unrounded partition bound. |
| [Fractional vertices at an integral optimum in pallet loading](fractional-vertices.pdf) · [TeX](fractional-vertices.tex) · [Archive](fractional-vertices-arxiv.tar.gz) | [Large denominators](fractional-vertices.md) can occur even when an integral optimum is available. |
| [Minimum grid counts and Baxter permutations in pallet loading](baxter-grids.pdf) · [TeX](baxter-grids.tex) · [Archive](baxter-grids-arxiv.tar.gz) | [Sharp grid counts](baxter-grids.md) on a family with isolated gaps. |
| [Counting crossings at a tight bar bound for pallet loading](crossing-ranks.pdf) · [TeX](crossing-ranks.tex) · [Archive](crossing-ranks-arxiv.tar.gz) | [Follow a crossing](crossing-ranks.md) at the bar bound. |
| [Reading paths in punctured rectangle tilings in polynomial bit time](bit-probes.pdf) · [TeX](bit-probes.tex) · [Archive](bit-probes-arxiv.tar.gz) | [Read the example and replay the verification](bit-probes.md) |
| [Joining two openings in a strip tiled by rectangles](single-spare.pdf) · [TeX](single-spare.tex) · [Archive](single-spare-arxiv.tar.gz) | [Read the example and replay the verification](single-spare.md) |
| [Four sides](four-sides.pdf) · [TeX](four-sides.tex) · [Archive](four-sides-arxiv.tar.gz) | [Order rules](four-sides.md) for filling a window with both lengths below the tile area. |
| [Path labels](transport.pdf) · [TeX](transport.tex) · [Archive](transport-arxiv.tar.gz) | [One description](reading-transport.md) of the labels of all walks between boundary and vacancy corners. |
| [Boundary labels](boundary-labels.pdf) · [TeX](boundary-labels.tex) · [Archive](boundary-labels-arxiv.tar.gz) | An [explicit tiler](boundary-labels.md) for several one-hole cases and a sharp threshold for interleaving on one column. |
| [What vacancy counts determine](vacancy-columns.pdf) · [TeX](vacancy-columns.tex) · [Archive](vacancy-columns-arxiv.tar.gz) | In sufficiently long strips, the [counts alone](vacancy-columns.md) suffice under a condition on residues. |
| [Marked lines](marked-lines.pdf) · [TeX](marked-lines.tex) · [Archive](marked-lines-arxiv.tar.gz) | Quadratic in the allowed waste, including a [reader for all five original inputs](marked-lines.md). |
| [What a vertical cut tells us](phase-strands.pdf) · [TeX](phase-strands.tex) · [Archive](phase-strands-arxiv.tar.gz) | The number of rectangular holes and transfers controls the word length. [Replay both types of record](phase-strands.md). |
| [Uniform tiling in two orientations](uniform-stairs.pdf) · [TeX](uniform-stairs.tex) · [Archive](uniform-stairs-arxiv.tar.gz) | A [boundary algorithm](uniform-stairs.md) fills finite cell regions with connected complement. Its polynomial bound in the explicit area allows both tile lengths to vary. |
| [Forced crossings and short certificates](forced-crossings.pdf) · [TeX](forced-crossings.tex) · [Archive](forced-crossings-arxiv.tar.gz) | The reader recovers omitted boxes and their coordinates. The theorem gives a short word and an explicit search bound. [Replay the family](replay-crossings.md). |
| [Return levels and cyclic arrays](return-levels.pdf) · [TeX](return-levels.tex) · [Archive](return-levels-arxiv.tar.gz) | The [reader](return-levels.md) handles a class of joint vacancy counts. A tie requires checking which minimum is being used. Some prescribed tables require exponentially many individual diagonal packets. |
| [Inverse intervals and perimeter bounds](inverse-intervals.pdf) · [TeX](inverse-intervals.tex) · [Archive](inverse-intervals-arxiv.tar.gz) | An [order reversal](inverse-intervals.md) preserves a partition under the stated near-half hypotheses for all four choices of signs. A second argument excludes the last tile on a pallet that fits 16,051,909 tiles. |
| [A sharp two-fifths limit](two-fifths.pdf) · [TeX](two-fifths.tex) · [Archive](two-fifths-arxiv.tar.gz) | When both period counts grow and the two short steps approach 2/5 under the stated hypotheses, 25/24 is sharp. A [two-integer certificate](two-fifths.md) describes finite physical examples approaching the bound. |
| [Smaller uniform length thresholds](threshold.pdf) · [TeX](threshold.tex) · [Archive](threshold-arxiv.tar.gz) | Below the area floor, arbitrary residues admit a decision for both walls at least $2\,000\,000ab$. At the floor a separate test handles large remainders. [Try the reader](threshold.md). |
| [Several vacancy residues](several-residues.pdf) · [TeX](several-residues.tex) · [Archive](several-residues-arxiv.tar.gz) | Compression for several allowed residue classes retains orientation counts and a prescribed mixed table under the stated parameters. [Checks](several-residues.md). |
| [Two-by-two vacancy tables](two-class-tables.pdf) · [TeX](two-class-tables.tex) · [Archive](two-class-tables-arxiv.tar.gz) | If one wall has a unique filling, decide prescribed pairings and orientation counts in the two-class family. [Examples](two-class-tables.md). |
| [Equal residue signs](signed-strips.pdf) · [TeX](signed-strips.tex) · [Archive](signed-strips-arxiv.tar.gz) | A sharp threshold when one wall has three fillings, with the order of the walls specified by the sign. [Run the finite checks](signed-strips.md). |
| [Sharp leading constants near reciprocal steps](dense-checkerboards.pdf) · [TeX](dense-checkerboards.tex) · [Archive](dense-checkerboards-arxiv.tar.gz) | Just above $1/k$, the constructive and necessary estimates have the same leading coefficient for each fixed $k\ge3$. [Two-bit reader](dense-checkerboards.md). |
| [Uncovered corners and boundary profiles](uncovered-corners.pdf) · [TeX](uncovered-corners.tex) · [Archive](uncovered-corners-arxiv.tar.gz) | Gaps beside auxiliary squares and near the wall give two further last-tile exclusions. [Examples](uncovered-corners.md). |
| [Counting lattice sites](mesh-bound.pdf) · [TeX](mesh-bound.tex) · [Archive](mesh-bound-arxiv.tar.gz) | A finite arithmetic test for rational steps gives exact optima on infinite families. [Check the example](mesh-bound.md). |
| [Sweeping the last tile into place](prefix-sweeps.pdf) · [TeX](prefix-sweeps.tex) · [Archive](prefix-sweeps-arxiv.tar.gz) | For short positive remainders and signed unit residues, the number of complete modular turns controls certificate length. An explicit product condition gives a construction. Three geometric obstructions give sharp examples. |
| [Diagonal packets](diagonal-packets.pdf) · [TeX](diagonal-packets.tex) · [Archive](diagonal-packets-arxiv.tar.gz) | A transfer around a cycle preserves the local packing rules and shortens a description. A single packet can be read without listing its tiles. |
| [One tile below the area bound](below-area.pdf) · [TeX](below-area.tex) · [Archive](below-area-arxiv.tar.gz) | At most nine grids suffice for the penultimate tile under the residue conditions with at least two fillings of each wall. [Check a layout](below-area.md). |
| [Short strips](short-strips.pdf) · [TeX](short-strips.tex) · [Archive](short-strips-arxiv.tar.gz) | A missing row level can exclude the area count for every width in a progression. [Try both outcomes](short-strips.md). |
| [A modular inverse close to one half](inverse-half.pdf) · [TeX](inverse-half.tex) · [Archive](inverse-half-arxiv.tar.gz) | The exact complementary-residue decision extends to unbounded tile aspect ratios on the positive side of the midpoint. [Test the displacements](replay-sweeps.md#when-the-inverse-is-near-one-half). |

### Which information does an upper bound remember?

| Paper and source | Result |
|---|---|
| [One extra unit of width](packet-rounds.pdf) · [TeX](packet-rounds.tex) · [Archive](packet-rounds-arxiv.tar.gz) | Four numerical thresholds can underestimate the necessary width by exponentially many units. In the separating interval exactly one tile is lost. The paper gives a packing and two-product prices, with queries for one tile or box. |
| [How much can two products prove?](marked-prices.pdf) · [TeX](marked-prices.tex) · [Archive](marked-prices-arxiv.tar.gz) | The row relaxation equals the best price with common minimizing columns. A complete search in one explicit two-parameter family reduces to linearly many quadratics. [Read the 29-bit example](replay-widths.md#checking-a-price). |
| [Comparing horizontal and vertical information](odd-layers.pdf) · [TeX](odd-layers.tex) · [Archive](odd-layers-arxiv.tar.gz) | On $141\times37$ with sides $6,7$ the row bound is $124-1/36$, the full placement bound is $124-1/6$, and 123 tiles fit. The ratio of the losses is unbounded. [Reproduce the comparison](odd-layers.md). |
| [Even layers](even-layers.pdf) · [TeX](even-layers.tex) · [Archive](even-layers-arxiv.tar.gz) | On $97\times26$ with sides $5,6$, 83 whole tiles fit and fractional weight $84-3/14$ is optimal. [The reader](even-layers.md) covers an infinite family. |
| [How many products a price needs](price-ranks.pdf) · [TeX](price-ranks.tex) · [Archive](price-ranks-arxiv.tar.gz) | On the 20 by 20 square with 3 by 5 tiles the minimum price is $186/7$ and needs three products. The [table-size bounds](replay-price-ranks.md) concern preserving arbitrary optimal prices. A single optimal witness can be short. |

### When is a short layout guaranteed?

| Paper and source | Result |
|---|---|
| [Recursive chains and cuts](chain-cuts.pdf) · [TeX](chain-cuts.tex) · [Archive](chain-cuts-arxiv.tar.gz) | The verifier allows chains, full cuts in one direction and restricted cuts in the other. At fixed width representation count and polynomial $K/(a\sqrt b)$ it is complete for that enlarged class, independent of the height representation count. |
| [How four grids can be placed](corner-grids.pdf) · [TeX](corner-grids.tex) · [Archive](corner-grids-arxiv.tar.gz) | Every packing by at most four grids can be matched or improved by alternating grids at the corners. On a 41 by 41 square the maximum in this class is 83, while eight grids fit 84. [Read the 78 bits](corner-grids.md). |
| [The cost of using just four grids](grid-growth.pdf) · [TeX](grid-growth.tex) · [Archive](grid-growth-arxiv.tar.gz) | For coprime sides $2\le a<b$ and both walls at least $2ab$, four grids lose at most $2a-3$ tiles. [Eleven grids](grid-growth.md) attain the area floor on a family where this loss is sharp. |
| [Comparing recursive chains and ordinary layouts](corner-pairs.pdf) · [TeX](corner-pairs.tex) · [Archive](corner-pairs-arxiv.tar.gz) | A sharp threshold for chains with full cuts at the specified pair of residue tables. For unrestricted layouts the two-rank bound is sharp when one wall has exactly two filling sums. [Replay both decisions](replay-corners.md). |
| [An exact vacancy threshold](diagonal-arrays.pdf) · [TeX](diagonal-arrays.tex) · [Archive](diagonal-arrays-arxiv.tar.gz) | For the specified complementary residues and odd sides differing by two, a [computer-assisted proof](replay-corners.md#from-necessary-conditions-to-an-exact-answer) decides all target counts. It includes arbitrary numbers of alternative filling sums on both walls. |
| [Full columns between two prescribed stacks](channel-distance.pdf) · [TeX](channel-distance.tex) · [Archive](channel-distance-arxiv.tar.gz) | Find the least distance for the order changes under the conservation hypotheses. With a bounded number of full stretches and the exterior and height conditions in Theorem 1.2, short grid witnesses suffice even if the stretches are exponentially long. |
| [A record that describes many grids](stair-records.pdf) · [TeX](stair-records.tex) · [Archive](stair-records-arxiv.tar.gz) | With prescribed orientation counts, four or five arithmetic progressions of grids can be shortest even when the grid minimum and the loss under full cuts exceed every polynomial. [Test the distinction](replay-stairs.md). |
| [Two units of waste](two-vacancies.pdf) · [TeX](two-vacancies.tex) · [Archive](two-vacancies-arxiv.tar.gz) | [Eleven grids](replay-two-vacancies.md) suffice for freely placed vacancies in an affirmative instance. Prescribing the positions or requiring extra space between gaps changes the problem. |
| [The first fractional gaps](three-units.pdf) · [TeX](three-units.tex) · [Archive](three-units-arxiv.tar.gz) | [Three unused units](replay-three-units.md) allow a fractional packing when whole tiles fail. With waste strictly below the short side, four units are necessary and sufficient for such an example. |

### Can the last tile fit?

| Paper and source | Result |
|---|---|
| [Why the last tile fails](central-hits.pdf) · [TeX](central-hits.tex) · [Archive](central-hits-arxiv.tar.gz) | Forced visits to certain residues give a bound with variable tile sides. For a subfamily, [Lean proves both directions](peak-bits.md) for one bit string. |
| [Choosing several covers](layered-flows.pdf) · [TeX](layered-flows.tex) · [Archive](layered-flows-arxiv.tar.gz) | A test using several layers excludes tile 5,694 of size $41\times87$ on $12995\times1563$. Six grids attain 5,693. |
| [Two journeys around a circle](winding-two.pdf) · [TeX](winding-two.tex) · [Archive](winding-two-arxiv.tar.gz) | Sharing positions across layers gives a necessary and sufficient test for the stated count under the paper's divisibility and size conditions. With $16\times53$ tiles, $3156\times469$ holds 1,745. |
| [Longer walks](wide-windings.pdf) · [TeX](wide-windings.tex) · [Archive](wide-windings-arxiv.tar.gz) | Letting the number of turns grow allows both layers and turns to be exponential. At height 386 with sides 19 and 44, width 1,567 gives exactly 723 tiles. |
| [Counting every walk](all-walks.pdf) · [TeX](all-walks.tex) · [Archive](all-walks-arxiv.tar.gz) | An optimized bound excludes the extra tile on $776564\times3835$ with sides $127,279$. Twelve grids give the maximum 84,048. |
| [Which offsets can a path reach?](residue-windows.pdf) · [TeX](residue-windows.tex) · [Archive](residue-windows-arxiv.tar.gz) | [Four grids](residue-windows.md) attain 5,474 tiles on an 80,874 by 5,102 board and 9,914 on a 269,720 by 9,396 board. The proof excludes the next tile in each case. |
| [Cancellation across a block of columns](signed-blocks.pdf) · [TeX](signed-blocks.tex) · [Archive](signed-blocks-arxiv.tar.gz) | A [183-bit word](signed-blocks.md) puts 1,605 tiles on a 7,474 by 721 board. The upper proof excludes tile 1,606 and extends to exponentially many possible turns. |
| [Counting visits to a column](crossing-times.pdf) · [TeX](crossing-times.tex) · [Archive](crossing-times-arxiv.tar.gz) | [Crossing times](replay-crossing-times.md) exclude weight 465,797 on $173221086\times357079$ even fractionally. A second construction uses half-integers to produce integral cuts for 3,005,132 tiles. |
| [Three layers of crossings](residue-schedule.pdf) · [TeX](residue-schedule.tex) · [Archive](residue-schedule-arxiv.tar.gz) | A repeated order certifies 1,200,902 tiles on $633546618\times886300$ with sides $21639,21608$. The minimum spacing proved for the order rule need not be a lower bound on all geometric packings. |
| [When one orientation determines the other](rank-grids.pdf) · [TeX](rank-grids.tex) · [Archive](rank-grids-arxiv.tar.gz) | For the height and residue conditions in Section 2, small waste gives a bound of $3(qL)^2$ grids. At ratio 15 to 37 a [312-grid certificate](replay-rank-grids.md) holds 694,456 tiles. |
| [Crossings at many levels](lifted-schedule.pdf) · [TeX](lifted-schedule.tex) · [Archive](lifted-schedule-arxiv.tar.gz) | For the progression of Section 2, a two-bit choice of axes determines a whole layout. The opening example holds 1,745,252 tiles. [Check the bits](replay-corners.md#many-layers). |
| [Two panels and arbitrarily many layers](layer-extension.pdf) · [TeX](layer-extension.tex) · [Archive](layer-extension-arxiv.tar.gz) | The [reader](layer_extension.py) checks repeated grids and staircases. Under conditions (1)–(5), fixed $d,R$ and the projection test, two panels with $O_{d,R}(1+g^2)$ boxes before repetition suffice. The existence proof does not compute the constant. |
| [A shifting staircase](flexible-layers.pdf) · [TeX](flexible-layers.tex) · [Archive](flexible-layers-arxiv.tar.gz) | The range with $R=15$ and $T=15q-8$ includes every $q$ allowed by the theorem when $d=1$. At $q=10$ just [250 boxes](replay-flexible-layers.md) hold 1,863,751 tiles. |

### How wide must a strip be?

| Paper and source | Result |
|---|---|
| [One tall tile in a full column](four-trials.pdf) · [TeX](four-trials.tex) · [Archive](four-trials-arxiv.tar.gz) | For the height profile in equation (1), four arithmetic trials give the optimum at every width. |
| [Staggering the rows](staggered-rows.pdf) · [TeX](staggered-rows.tex) · [Archive](staggered-rows-arxiv.tar.gz) | At height 3,031, exactly 57,088 units of width are needed for 8,127 tiles of size $141\times151$. The general construction also gives lower and upper bounds when they differ. |
| [The 43-lane construction](two-tracks.pdf) · [TeX](two-tracks.tex) · [Archive](two-tracks-arxiv.tar.gz) | The last example in the staggered-row table needs width 262,273 for 24,123 tiles. [Read any tile](two_track_reader.py) by searching the packet boundaries. |
| [When the track count suffices](track-bound.pdf) · [TeX](track-bound.tex) · [Archive](track-bound-arxiv.tar.gz) | For the reduced ratio $x/y=s/h$, equality of the weighted schedule bound is characterized by $x^2+y^2-Kxy\le1$. Here $K$ is the paper's number of rows in the array, unrelated to unused area. |
| [Where a tile sits in a stretched array](track-stretch.pdf) · [TeX](track-stretch.tex) · [Archive](track-stretch-arxiv.tar.gz) | The [indexed layout](track_stretch.py) permits direct tile access through every stretching case of the preceding construction. Widths 25,159 and 25,160 give optima 4,588 and 4,589 at height 2,847 with sides 121 and 129. |
| [Two changes near a multiple](zero-width.pdf) · [TeX](zero-width.tex) · [Archive](zero-width-arxiv.tar.gz) | The same tile and height can have exponentially many separate intervals where two width choices suffice. [A single bit](replay-corners.md#consecutive-counts) selects a construction. |
| [Consecutive optima](consecutive-width.pdf) · [TeX](consecutive-width.tex) · [Archive](consecutive-width-arxiv.tar.gz) | Each of exponentially many consecutive counts is optimal on a proved interval. At height 2,847 the [combined tests](replay-corners.md#consecutive-counts) decide all requests from width 25,149 to 25,163 except 4,587 at 25,150. |
| [Covers by short intervals](short-covers.pdf) · [TeX](short-covers.tex) · [Archive](short-covers-arxiv.tar.gz) | [All integer budgets](short-covers.md) in a specified family. With sides 161 and 169, 15,250 tiles at height 4,910 require width 84,509. |
| [A majority of tall rows](tall-majority.pdf) · [TeX](tall-majority.tex) · [Archive](tall-majority-arxiv.tar.gz) | Two width tests apply when a stack has at least as many tall rows as short ones. The last example needs width 57,701 for 4,669 tiles. |
| [Two sharper interval bounds](cover-prices.pdf) · [TeX](cover-prices.tex) · [Archive](cover-prices-arxiv.tar.gz) | Two inequalities can each rule out a proposed width when the other one allows it, at arbitrary recursion depth. [Check the numbers](cover_prices.py). |
| [Long runs of bands](repeated-bands.pdf) · [TeX](repeated-bands.tex) · [Archive](repeated-bands-arxiv.tar.gz) | [A 91-bit record](repeated-bands.md) gives 8,774 tiles at height 5,367 with sides 301 and 326. The minimum width is 160,418. |
| [Nine repeated blocks](repeated-blocks.pdf) · [TeX](repeated-blocks.tex) · [Archive](repeated-blocks-arxiv.tar.gz) | An exact schedule budget $\lceil63t/166\rceil$ for the stated profiles with $t$ stacks. An example uses a [93-bit record](repeated_blocks.py) for 104,746 tiles. |

## How two vacant squares change the problem

A pallet measuring 20,101 by 20,302 fits **40,405** tiles of size 100 by 101. Only two units of area remain. One can check this by packing **125** tiles of size 5 by 6 on a pallet measuring 56 by 67. The same two units remain. The [proof](waste-kernel.pdf) explains why the small instance and the original one have the same answer.

![40,405 tiles reduce to 125. The reduced packing and a fourfold enlargement of its center show the two unit gaps.](allowed-waste.svg)

Divide all lengths by the greatest common divisor of the tile lengths and round the walls down. Call the resulting walls $W,H$, the tile lengths $a,b$, and the area left by exactly $n$ tiles $K=WH-nab$. Negative $K$ rules out a packing. For $K\ge0$ the [reduction](waste_kernel.py) produces an equivalent five-integer input of $O(\log(K+2))$ bits in polynomial bit time. The original explicit word for the smaller board takes $O((K+1)^4)$ bits. The [marked-line word](marked-lines.md) reduces this to $O((K+1)^2)$ bits. This proves NP membership when the allowed waste is bounded by a fixed polynomial in the original bit length, even if **both** reduced walls are exponentially long. In general $K$ can also be exponential.

[Run this example](replay-geometry.md#two-vacant-squares) · [Geometric certificates](replay-geometry.md) · [Orientation counts](replay-counts.md) · [Prior work](prior-work.md) · [Formal scope](lean/README.md)

## How many tiles point each way?

A $109\times109$ pallet holds exactly **140** tiles of size $7\times12$. A surprising obstacle to proving this is that even assigning weights to **every possible placement** allows 141. The weights can add up to whole numbers in both orientations, 68 and 73. Yet a packing has to pass the same counts of intersections through every change of scale. [The proof](sampled-scales.pdf) uses this extra condition. [Check the fractional example](replay-counts.md#sample-and-degree-tests) or [run all 684 benchmark boards](replay-counts.md#cover-iiib).

A **split** specifies how many tiles have their longer sides horizontal and how many have them vertical. A necessary test can rule out a split. Passing one need not give a layout. To reject a total we must rule out **every** split at that total. To accept it one verified packing suffices.

| Paper and source | What it establishes |
|---|---|
| [Changing both tile sides](scale-bounds.pdf) · [TeX](scale-bounds.tex) · [Archive](scale-bounds-arxiv.tar.gz) | Optimize modular bounds in polynomial bit time. Two tests certify rejection within this method. When both orientations fit, the pair can be encoded in one integer below $4(WH)^6$. |
| [Shared counts at all scales](sampled-scales.pdf) · [TeX](sampled-scales.tex) · [Archive](sampled-scales-arxiv.tar.gz) | Use the same integer intersection counts after changing the tile lengths. On $214\times116$ the scales together exclude tile 132 of size $11\times17$. |
| [Full rows and columns](saturated-lines.pdf) · [TeX](saturated-lines.tex) · [Archive](saturated-lines-arxiv.tar.gz) | A fully occupied column restricts every row it crosses. Keeping the numbers of crossings on all sampled lines gives a stronger test. Three integers certify passage, which can still leave the packing impossible. |
| [Width needed by packets](packet-lanes.pdf) · [TeX](packet-lanes.tex) · [Archive](packet-lanes-arxiv.tar.gz) | A packet is a row of tiles in one orientation. For $37\times41$ tiles on a pallet 497 high, increasing the width from 4,063 to 4,064 changes the optimum from 1,330 to 1,331. |
| [Triangular widths](profile-splits.pdf) · [TeX](profile-splits.tex) · [Archive](profile-splits-arxiv.tar.gz) | When the fitting count pairs have a triangular convex hull, every optimal split has a four-grid witness. One tile below the optimum a prescribed split can need exponentially many grids. |
| [Interleaved layers](interleaved-layers.pdf) · [TeX](interleaved-layers.tex) · [Archive](interleaved-layers-arxiv.tar.gz) | Decide prescribed counts for triangular widths when at most two vertical tiles fit in a column, and on families with arbitrarily many levels. |
| [Moving intervals](moving-runs.pdf) · [TeX](moving-runs.tex) · [Archive](moving-runs-arxiv.tar.gz) | At some optima even the sampled positions of one orientation require exponentially many moving intervals with monotone endpoints, regardless of the sample chosen. |
| [More indices per record](pallet-polygons.pdf) · [TeX](pallet-polygons.tex) · [Archive](pallet-polygons-arxiv.tar.gz) | On an explicit family every optimum requires exponentially many positive affine records with two or three integer indices. Four indices permit a bounded number of records. Even cancellation can leave a superpolynomial obstruction with two. |
| [One vacant unit](weighted-vacancy.pdf) · [TeX](weighted-vacancy.tex) · [Archive](weighted-vacancy-arxiv.tar.gz) | For one unit of waste after normalization, inspect four candidate cells. A fractional exact cover of a board missing a cell gives a tiling by at most eight grids. |
| [Four projections](crossed-slots.pdf) · [TeX](crossed-slots.tex) · [Archive](crossed-slots-arxiv.tar.gz) | [Compute the optimum](replay-counts.md#four-projections) in the specified family of crossed residues through sixteen vacancies, with further intervals for unbounded waste. A change at fourteen allows 11,898 tiles on $5126\times2089$. |
| [A movable hole](one-hole-splits.pdf) · [TeX](one-hole-splits.tex) · [Archive](one-hole-splits-arxiv.tar.gz) | For the movable rectangular holes in the theorem, at most two origins suffice to realize all attainable horizontal counts. Each tiling produced uses at most fourteen grids. |
| [A specified rectangular hole](fixed-hole-counts.pdf) · [TeX](fixed-hole-counts.tex) · [Archive](fixed-hole-counts-arxiv.tar.gz) | The possible horizontal counts form one arithmetic progression, possibly empty, of step $ab/\gcd(a,b)^2$. Twenty grids suffice. A fractional exact cover exists precisely when a tiling exists. |
| [Prescribed regions](wide-masks.pdf) · [TeX](wide-masks.tex) · [Archive](wide-masks-arxiv.tar.gz) | Reduce a rectilinear tiling instance by its number of boundary lines. Decide the wide-slab case with at most one hole in polynomial bit time. |

## What the certificates can describe

On a $43\times26$ board, recursive five-block packings of $3\times7$ tiles stop at **52**. A different arrangement fits **53**. In an infinite extension, a first split into rectangular children can itself require exponentially many children. The [width formula](width_threshold.py) still describes an optimum in linearly many bits. This separates two ways of describing the same physical layouts.

| Paper and source | What it establishes |
|---|---|
| [Allowed waste](waste-kernel.pdf) · [TeX](waste-kernel.tex) · [Archive](waste-kernel-arxiv.tar.gz) | Reduce all five integers to $O(\log(K+2))$ bits. Preserve the answer and check a word for the smaller board. |
| [Cost of checking a word](word-cost.pdf) · [TeX](word-cost.tex) · [Archive](word-cost-arxiv.tar.gz) | [Lean](lean/README.md#binary-verification-cost) verifies the sharp sixth-degree worst-case charge in the combined bit length for the stated register model. The paper also gives a multitape simulation. |
| [Two large walls](uniform-walls.pdf) · [TeX](uniform-walls.tex) · [Archive](uniform-walls-arxiv.tar.gz) | When $2\le a<b$ and both walls reach $10^{23}ab$, a residue test decides every request below the area floor. The last tile can still fail. |
| [Matching areas](inverse-areas.pdf) · [TeX](inverse-areas.tex) · [Archive](inverse-areas-arxiv.tar.gz) | Use a modular inverse and two vacancy patterns to bound the area needed for an exact answer. |
| [Recursive chains](recursive-chains.pdf) · [TeX](recursive-chains.tex) · [Archive](recursive-chains-arxiv.tar.gz) | Compress repeated moves and reuse subtrees. A wall with a unique representation gives a polynomial-time algorithm within this class. |
| [How many children?](first-split.pdf) · [TeX](first-split.tex) · [Archive](first-split-arxiv.tar.gz) | An optimum on $43\times26$ with $3\times7$ tiles needs at least eight children in a first split. In the family this number is unbounded. |
| [Shared subtrees](tight-corners.pdf) · [TeX](tight-corners.tex) · [Archive](tight-corners-arxiv.tar.gz) | In one family an optimum tree needs exponentially many nodes but has a linear number of distinct subtrees. A different family defeats the chain rule. |
| [Sampled intervals](projections.pdf) · [TeX](projections.tex) · [Archive](projections-arxiv.tar.gz) | Reconstruct a packing from two lists of rectangular groups of samples. Some optima require exponentially many groups. |
| [Periodic prescriptions](affine-projections.pdf) · [TeX](affine-projections.tex) · [Archive](affine-projections-arxiv.tar.gz) | Completing one specified kind of periodic data is PSPACE-complete. Those extra data change the problem. |
| [Prescribed holes](prescribed-holes.pdf) · [TeX](prescribed-holes.tex) · [Archive](prescribed-holes-arxiv.tar.gz) | An integral region with boundary on $k$ lines, if tileable, admits a tiling by $k^{O(k)}$ grids. |
| [Fixed obstacles](unit-obstacles.pdf) · [TeX](unit-obstacles.tex) · [Archive](unit-obstacles-arxiv.tar.gz) | A unit-square optimum in a region with boundary on $k$ lines uses $O(k^6)$ grids. Prescribing every horizontal tile leads to an NP-complete extension. |

## When one strip gains an extra tile

| Paper and source | What it establishes |
|---|---|
| [The first extra tile](width-threshold.pdf) · [TeX](width-threshold.tex) · [Archive](width-threshold-arxiv.tar.gz) | The optimum for $5\times16$ tiles rises from 198 on $257\times62$ to 261 on $337\times62$. The new strip holds 62. |
| [Two shifted walls](shifted-walls.pdf) · [TeX](shifted-walls.tex) · [Archive](shifted-walls-arxiv.tar.gz) | Determine when a strip one unit high makes room for one more tile. A second family allows two large offsets. |
| [Ordered crossings](ordered-crossings.pdf) · [TeX](ordered-crossings.tex) · [Archive](ordered-crossings-arxiv.tar.gz) | A quadratic inequality rules out some critical widths. For one family the inequality is also sufficient. |
| [Reflected crossings](reflected-crossings.pdf) · [TeX](reflected-crossings.tex) · [Archive](reflected-crossings-arxiv.tar.gz) | Turn unused positions into a second crossing table. The construction and the converse have different hypotheses. |
| [One more row](displacement.pdf) · [TeX](displacement.tex) · [Archive](displacement-arxiv.tar.gz) | Recover a height threshold from changes in tile positions. On $899\times1479$, exactly 2,412 tiles of size $19\times29$ fit. |
| [Interlaced columns](interlaced-columns.pdf) · [TeX](interlaced-columns.tex) · [Archive](interlaced-columns-arxiv.tar.gz) | An extra strip of width 9 raises the optimum from 263 to 270 in the $9\times31$ example. |
| [Two sweeps](linear-sweeps.pdf) · [TeX](linear-sweeps.tex) · [Archive](linear-sweeps-arxiv.tar.gz) | Determine the threshold in families where both the number of bands and the excess over a residue bound grow. |

</details>

## The remaining question

For both reduced walls at least $2\,000\,000ab$, the [uniform threshold theorem](threshold.pdf) leaves at most the area floor to check. It also decides that count when the area remainder $t$ satisfies $4t\ge2ab+a^2$ for $a<b$. A packing at the smaller count and a proof that the larger one is impossible are different tasks. Width reduction, changing the tile lengths and sharing repeated subtrees all shorten some descriptions. None currently gives a complete polynomial-bit description for all attainable last tiles. There are also difficult boards outside the large-wall hypotheses.

Nazeeh Abdul-Hadi selected the problem and directed the investigation, verification and release. OpenAI Codex developed the arguments, examples, programs, formal proofs, illustrations and manuscripts and conducted the automated reviews. Individual papers credit the prior sources they use. These are research preprints. Independent computational checks and formalized statements are identified separately.

<details>
<summary>Earlier results by case, source files and detailed reproduction notes</summary>

## Earlier results by case

**[Mixed vacancies and modular inverses](mixed-vacancies.pdf) give two sharp height tests.** On a pallet of width 874, the optimum for $13\times46$ tiles rises from 1,478 at height 1,012 to 2,353 at height 1,610. The new strip holds 874 tiles. Repacking recovers the area of one more. A second construction fits all 2,598 tiles of size $21\times32$ on $992\times1760$ in eight grids. The [stack reader](inverse_stacks.py) and [backward steps](reverse_steps.py) give direct access to any tile. [Compare the layouts](https://nazeeh111.github.io/research/pallet-loading/#vacancies) · [Decision ranges and checks](verification.md#mixed-vacancies) · [Lean scope](lean/README.md#mixed-vacancies)

**[Staggered grids](staggered-grids.pdf) allow many changes of position at once.** For $30\times91$ tiles the optimum rises from 9,742 on $4004\times6643$ to 13,747 on $4004\times9373$. The extra strip holds 4,004 tiles and rearranging the rest gains one more. Both wall lengths, both period counts and the number of returns to earlier columns can all be exponential. [Lean](lean/FoldedGrids.lean) proves the construction for variable parameters. The paper also excludes the last tile on shorter pallets. [Decision ranges and checks](verification.md#staggered-grids) · [Formal scope](lean/README.md#staggered-grids)

**[Paired crossings](paired-crossings.pdf) gives a sharp height threshold.** On $34839\times114219$, all 205,075 tiles of size $44\times441$ allowed by area fit. Two groups change position at once and share a supply of vertical tiles between them. The [certificate](paired_crossings.py) specifies how to find any tile even if the number of changes is exponential. [Lean](lean/PairedExamples.lean) proves two infinite families independently. [Decision range and replay](verification.md#paired-crossings) · [Formal scope](lean/README.md#paired-crossings)

**[Successive crossings](successive-crossings.pdf) settles the 61,052-tile request.** With $34\times171$ tiles on $10431\times34029$, a change at row 170 makes room for twenty vertical tiles to start on the same side of a central group. Counting several crossings together also rules out the last tile in other families with exponentially many crossings. [Lean](lean/AffineLayout.lean) verifies six families by comparing the constant and linear terms in the positions and sizes of blocks. [Replay](verification.md#successive-crossings) · [Formal scope](lean/README.md#successive-crossings)

**[Horizontal ranks](horizontal-ranks.pdf) settles another set of last-tile decisions.** On $8357\times27263$, area allows 48,913 tiles of size $34\times137$. The order of vertical intervals rules out the last tile. The [verifier](multiples.py) also handles an exact family with exponentially many changes of position. For a separate family, [Lean](lean/FourMoves.lean) proves the exact count by fitting 21 grids and three staircases, including 5,661 tiles of size $15\times46$ on $1196\times3266$. [Replay and limits](verification.md#horizontal-ranks) · [Formal scope](lean/README.md#horizontal-ranks)

**[Multiples of the long side](long-multiples.pdf) gives exact optima on a family where both period counts can be exponential.** For $8\times17$ tiles, increasing the pallet from $221\times493$ to $221\times629$ adds room for 222 tiles, although the added strip holds only 221. The [verifier](multiples.py) checks a linear-bit record by arithmetic. [Lean](lean/Returns.lean) verifies a staircase that can return to earlier columns, including the optimum of 4,658 tiles of size $16\times49$ on a square of side 1,911. [Decision ranges and replay](verification.md#multiples-of-the-long-side) · [Formal scope](lean/README.md#multiples-of-the-long-side)

**[One change in each line capacity](one-change.pdf) gives an interval of at most two consecutive counts and exact decisions for several families.** On a $425\times425$ square, area permits 602 tiles of size $12\times25$, but only 601 fit. On $1007\times381$, 17 grids fit 575 tiles of size $18\times37$. [Lean](lean/TwoSplit.lean) proves this second optimum for a whole family. The [algorithm](one_change.py) also decides every profile in the paper with remainder one, including cases where both walls, both tile sides and the number of groups grow exponentially in the input length. It can find any specified tile without listing the groups. [Exact ranges and checks](verification.md#one-change-in-each-line-capacity) · [Lean scope](lean/README.md#one-change-in-each-line-capacity)

**[Projected columns and matched intervals](matched-intervals.pdf) gives an exact decision on more binary inputs even when the number of tile groups is exponential.** Four grids fit 68 tiles of size $11\times15$ on a $118\times97$ pallet. A 69th tile would require four separated groups of interval starts where only three exist. [Lean](lean/FourArms.lean) proves the optimum throughout a family containing this example. A separate [one-sample formula](lean/OneSample.lean) gives 328 tiles of size $14\times67$ on $1139\times271$. The [verifier](packet_bounds.py) checks the long-strip schedules without expanding them. [Exact ranges and checks](verification.md#matched-intervals) · [Lean scope](lean/README.md#matched-intervals)

**[Sample order and exact counts](sample-order.pdf) gives a polynomial bit-time decision on two more classes of long pallets.** Six grids fit 423 tiles of size $9\times31$ into a $435\times272$ board. Another tile would leave only 24 empty squares. The order in which the columns use those squares forces a score of at most seven where nine is required. [Lean](lean/OrderedColumns.lean) checks the exact optimum across the family. For variable tile sizes the [verifier](pass_bounds.py) checks a short description without expanding the packing, including a family with $24t-4$ frames. [Verification](verification.md#sample-order) · [Lean scope](lean/README.md#sample-order)

**[Band movements and sharp bounds](band-moves.pdf) settle the last count on two classes of long pallets in polynomial bit time.** The [movement test](band_walk.py) decides whether two prescribed totals can be distributed among consecutive groups of bands. A [second test](per_pass.py) counts the possible returns as the rows advance. A direct [grid lookup](phase_bounds.py) works even when the number of movements is exponential. Eight grids fit 141 rectangles of size $7\times10$ on a $126\times79$ board. At width 196 the optimum is 220. [Lean](lean/ZeroColumns.lean) checks both bounds for the whole two-parameter family. [Verification](verification.md#band-movements) · [Lean scope](lean/README.md#band-movements)

**[Interval selection and repeated exchanges](intervals.pdf) give an exact formula with a polynomial-bit certificate even when the number of exchanges is exponential.** Theorem 1.1 allows all five inputs to grow. A [grid lookup](gap_ladder.py) takes the index directly. For example, nine grids fit 157 tiles of size $7\times17$ on a $164\times115$ board. [Lean](lean/ThreeProbes.lean) excludes a 158th and proves the optimum for every extension by a multiple of 119 in width. A larger class of long boards has a [guaranteed count and upper bound](gap_return.py) at most one apart. The last count may remain undecided. [Reproduction](verification.md#interval-selection) · [Lean scope](lean/README.md#interval-selection)

**[Sampled phase words](wall-words.pdf) give a decision procedure through the first excess over the bar bound.** With coprime reduced sides $a<b$, let $W,H$ be the compacted walls. Put $r=W\bmod b$, $t=H\bmod b$ and $D_b=\min(rt,(b-r)(b-t))$. The new case is $WH-nab=D_b+b$. The [effective algorithm](effective.py) also covers every requested count for $a\le6$. The bound depends on the numerical value of $a$. [Reproduce the checks](verification.md#sampled-phase-words) · [Lean scope](lean/README.md#sampled-phase-words)

**[Circle covers and width reductions](turns.pdf) give an effective algorithm parameterized by the shorter reduced tile side $a$.** With coprime sides $a<b$, it covers every shorter compacted wall of length $H\ge\lfloor3(a-1)/2\rfloor b$ and additional smaller heights. Both pallet dimensions can be exponentially large. On the long strips covered by the arithmetic tests, the [verifier](turns.py) checks a packing within one tile of a proved upper bound. It uses a linear number of bits and [computes any one grid](arc_schedule.py) without expanding the layout. The last count can require a separate search. [Replay the certificates](verification.md#circle-covers) · [Lean scope](lean/README.md#circle-covers)

**An exact algorithm covers long strips of height below four long tile sides.** After gcd normalization let $a\le b$ be the tile sides and $W,H$ the pallet dimensions in either order. When $H<4b$ and $W\ge80(a+1)ab$, the optimum takes polynomial bit time. The [proof](four-heights.pdf) resolves the last two-band case in this range. It gives [direct access to the grids](two_band.py) without expanding a sequence of exchanges. For $H<4b$ at every width there is now an effective bound polynomial in $a$ on the number of grids in some optimum. [Reproduce the results](verification.md#below-four-long-sides).

**A sharp height threshold holds for arbitrarily large binary inputs.** For coprime tile sides $4\le a<b$, put $p=ab$ and $H_0=(3a-4)b+4$. The [long-strip paper](long-strips.pdf) gives an exact polynomial-bit decision for $H\ge H_0,\ W\ge30ap$, and for $\min(W,H)\ge H_0,\ WH\ge400ap^2$. Its certificate has linear bit length even when the number of rows and steps per row are both exponential. For every $a\ge5,\ b\equiv1\bmod a$, height $H_0-1$ fails to attain the modular bound at arbitrarily large widths. [Reproduce the threshold, its sharpness and direct access](verification.md#sharp-height-threshold).

**The [variable-long-side paper](bar-equality.pdf) gives an effective bound in the shorter tile side $a$ for two classes of inputs.** First, decide whether the lower bound on waste from the longer tile side $b$ can be met exactly, before rounding. Second, compute the optimum for every requested count when the shorter compacted pallet wall is at least $a^3$ from every multiple of $b$. Both algorithms take $2^{\mathrm{poly}(a)}L^{O(1)}$ bit time, where $L$ is the input bit length. In the second class some optimum uses only $\mathrm{poly}(a)$ grids. [Lean](lean/README.md#variable-long-side) checks the simultaneous change of dimensions and two families of exact decisions.

**For every fixed shorter tile side after gcd reduction, binary pallet loading is in P.** A constant $M(a)$ bounds the number of grids in some optimum, even as the other tile side, the two pallet dimensions and the number of copies vary. [The Lean theorem](lean/FixedSide.lean) quantifies over the five original inputs. The proof does not give a computable bound for $M(a)$ as a function of $a$.

**For normalized tiles $3\times b$ we now give an explicit algorithm.** It constructs an optimum on every pallet in polynomial bit time. Both walls at least $5b$ guarantee the classical bar bound. A sequence of squares of side $5b-3$ shows the threshold factor is sharp. [Lean proves both statements about the threshold](lean/README.md#short-side-three).

**Unrestricted TOPP 55 remains open.** The [status check](prior-work.md) covers papers, public proof threads and repositories through 1 January 2027. The uniform bounds paper gives a polynomial-time packing interval on every input. When the shorter normalized wall is below four long tile sides, at most two consecutive counts remain. For three of the four possible forms of a filling sum the interval is a single count. The two-band test also resolves the fourth form on sufficiently long strips.

| Paper | Files |
| --- | --- |
| Mixed vacancies and modular inverses in pallet loading | [PDF](mixed-vacancies.pdf) · [LaTeX](mixed-vacancies.tex) · [arXiv source bundle](mixed-vacancies-arxiv.tar.gz) |
| Staggered grids and height obstructions in pallet loading | [PDF](staggered-grids.pdf) · [LaTeX](staggered-grids.tex) · [arXiv source bundle](staggered-grids-arxiv.tar.gz) |
| Paired crossings in pallet loading | [PDF](paired-crossings.pdf) · [LaTeX](paired-crossings.tex) · [arXiv source bundle](paired-crossings-arxiv.tar.gz) |
| Successive crossings in pallet loading | [PDF](successive-crossings.pdf) · [LaTeX](successive-crossings.tex) · [arXiv source bundle](successive-crossings-arxiv.tar.gz) |
| Horizontal ranks in pallet loading | [PDF](horizontal-ranks.pdf) · [LaTeX](horizontal-ranks.tex) · [arXiv source bundle](horizontal-ranks-arxiv.tar.gz) |
| Pallet loading on multiples of the long side | [PDF](long-multiples.pdf) · [LaTeX](long-multiples.tex) · [arXiv source bundle](long-multiples-arxiv.tar.gz) |
| Pallet loading with one change in each line capacity | [PDF](one-change.pdf) · [LaTeX](one-change.tex) · [arXiv source bundle](one-change-arxiv.tar.gz) |
| Projected columns and matched intervals in pallet loading | [PDF](matched-intervals.pdf) · [LaTeX](matched-intervals.tex) · [arXiv source bundle](matched-intervals-arxiv.tar.gz) |
| Sample order and exact counts in pallet loading | [PDF](sample-order.pdf) · [LaTeX](sample-order.tex) · [arXiv source bundle](sample-order-arxiv.tar.gz) |
| Band movements and sharp bounds for pallet loading | [PDF](band-moves.pdf) · [LaTeX](band-moves.tex) · [arXiv source bundle](band-moves-arxiv.tar.gz) |
| Interval selection and repeated exchanges in pallet loading | [PDF](intervals.pdf) · [LaTeX](intervals.tex) · [arXiv source bundle](intervals-arxiv.tar.gz) |
| Sampled phase words and the first excess in pallet loading | [PDF](wall-words.pdf) · [LaTeX](wall-words.tex) · [arXiv source bundle](wall-words-arxiv.tar.gz) |
| Circle covers and width reductions for pallet loading | [PDF](turns.pdf) · [LaTeX](turns.tex) · [arXiv source bundle](turns-arxiv.tar.gz) |
| Pallet loading below four long sides | [PDF](four-heights.pdf) · [LaTeX](four-heights.tex) · [arXiv source bundle](four-heights-arxiv.tar.gz) |
| A sharp height threshold for pallet loading on long strips | [PDF](long-strips.pdf) · [LaTeX](long-strips.tex) · [arXiv source bundle](long-strips-arxiv.tar.gz) |
| Effective bounds for pallet loading with a variable long side | [PDF](bar-equality.pdf) · [LaTeX](bar-equality.tex) · [arXiv source bundle](bar-equality-arxiv.tar.gz) |
| Pallet loading with tiles of short side three | [PDF](short-three.pdf) · [LaTeX](short-three.tex) · [arXiv source bundle](short-three-arxiv.tar.gz) |
| A finite basis for pallet loading with one tile side fixed | [PDF](fixed-side.pdf) · [LaTeX](fixed-side.tex) · [arXiv source bundle](fixed-side-arxiv.tar.gz) |
| Uniform waste bounds and short certificates for pallet loading | [PDF](pallet.pdf) · [LaTeX](pallet.tex) · [arXiv source bundle](pallet-arxiv.tar.gz) |

[Verification and limits](verification.md) · [Contributions and review](verification.md#contributions-and-review) · [Lean proofs](lean/) · [TOPP statement](https://topp.openproblem.net/p55)

## What can be decided or verified?

Divide the tile sides by their gcd, and floor the two scaled wall lengths. Write $W,H$ for these lengths, $a\le b$ for the reduced sides, $p=ab$, $K=WH-np$ and $L$ for the original input bit length. A grid is a filled rectangular array of identically oriented tiles.

| Domain | Result | Proof or implementation |
| --- | --- | --- |
| $W=(Ja+hx)b$, $H=(Ka+t)b$ with $hb\equiv1\bmod a$ and $1\le hx,t<a$ | For $J,K\ge1$ the area bound or one less. If $J=1$ and $hx+t\le a$, two arithmetic comparisons give the exact optimum. Backward steps treat further heights. | [Paper](mixed-vacancies.tex) · [Stack verifier](inverse_stacks.py) · [Backward verifier](reverse_steps.py) · [Audit](audit_inverse_stacks.py) |
| Equations (1)–(2) of Staggered grids | The area bound is attained if $m\le q\min(d,(K-1)J+1)$. A separate necessary condition gives exact height thresholds for $J=1$. The test transfers to equal line capacities. | [Paper](staggered-grids.tex) · [Grids](staggered_grids.py) · [Verifier](multiples.py) · [Transfer](capacity_lift.py) |
| Equations (1)–(2) of Paired crossings with $d\ge2u$, also $d=2u-1$ for even $u$ | For all positive height parameters $\ell$, the area bound is attained exactly for $\ell\ge\min(m,u)$. Otherwise the loss is one tile. | [Paper](paired-crossings.tex) · [Verifier](multiples.py) · [Audit](audit_paired_crossings.py) |
| Critical height in (1)–(3) of Successive crossings | Exact for $(u,d)=(5,5),(6,5),(7,6)$ and further thresholds for unbounded odd $u$. | [Paper](successive-crossings.tex) · [Verifier](multiples.py) · [Audit](audit_crossings.py) |
| One width period, unit remainder and $l=u$ as in (1)–(3) | Exact for $u=4$ and for $u=5,\ d=4$, with further results for unbounded $u$. | [Paper](horizontal-ranks.tex) · [Verifier](multiples.py) · [Audit](audit_ranks.py) |
| $b=da+1$, both walls multiples of $b$ and at least $ab$ | The area bound or one less. Theorems 1.2 and 1.4 decide specified cases even with unbounded period counts. | [Paper](long-multiples.tex) · [Verifier](multiples.py) · [Audit](audit_multiples.py) |
| One increase from zero to one in the extra short-side count on each axis, as in (1) of the paper | Polynomial bit-time bounds at most one apart. Exact decisions include the entire case with remainder one. | [Paper](one-change.tex) · [Verifier](one_change.py) · [Audit](audit_changes.py) |
| $H=(d+k)a+\beta b$ with $d=\lfloor b/a\rfloor$, $2\le\beta<a$, $1\le k\le d$ | Polynomial bit-time decisions on the long strips specified in Theorems 1.2 and 9.1. Theorem 1.1, Theorem 8.3 and Corollary 8.4 need no extra width threshold. | [Paper](matched-intervals.tex) · [Search](packet_cost.py) · [Verifier](packet_bounds.py) · [Audit](audit_packets.py) |
| Unique height filling with $2b<\alpha a<3b$, or the one-sample case of Theorem 1.1 | Exact polynomial bit-time optimization under the [size conditions](sample-order.tex). The six-grid family in Theorem 1.2 has its own width range. | [Verifier](pass_bounds.py) · [Paired advances](paired_pass.py) · [Ordered test](ordered_columns.py) · [Audit](audit_order.py) |
| Two tight slopes or a limited number of returns per pass under the band movement hypotheses | Exact decisions on long pallets and endpoint exclusions at every width. The [paper](band-moves.tex) gives the precise ranges in Theorems 4.2, 5.2 and 5.4. [Verifier](phase_bounds.py) · [Audit](audit_phases.py) |
| Repeated exchanges under Theorem 1.1, including $(164+119j)\times115$ with $7\times17$ tiles | Polynomial bit time and direct access to an optimal layout. This example takes $157+115j$ tiles. | [Paper](intervals.tex) · [Lookup and verifier](gap_ladder.py) · [Lean](lean/ThreeProbes.lean) |
| Height and residue conditions (1)–(3) of the interval paper | Upper bound at any width. Theorem 2.2 gives consecutive counts on long boards. Theorem 8.1 tests a single filled gap exactly. | [Bounds](gap_return.py) · [Indexed geometry](gap_schedule.py) · [Audit](audit_gaps.py) |
| On compacted walls, $WH-nab\le D_b+b$, or $a\le6$ at any count | Effective decision with $2^{2^{\mathrm{poly}(a)}}L^{O(1)}$ bit cost. Enable exhaustive mode for completeness. | [Theorems 1.1 and 1.2](wall-words.tex) · [Decision](effective.py) · [Sample tests](wall_words.py) · [Replay](audit_words.py) |
| $4\le a<b$, $ad=b+1$, board $(3b+1+abj)\times(4b+3)$ for $j\ge0$ | Exact optimum $12d+(4b+3)j$ in seven grids. | [Proposition 6.1](wall-words.tex) · [Lean](lean/TwoTurns.lean) · [Tests](test_wall_words.py) |
| Shorter compacted wall $H=\alpha a+\beta b$, $0\le\alpha<b$, with $\beta=0$, $\alpha a<(\beta+2)b$ or $2\beta\ge a-2$ | Exact algorithm in $2^{2^{\mathrm{poly}(a)}}L^{O(1)}$ bit time. Some optimum has at most $2^{\mathrm{poly}(a)}$ grids. | [Theorem 1.1](turns.tex) · [One-slot width reduction and arithmetic tests](turns.py) · [Independent replay](audit_turns.py) |
| $W=131+522j,\ H=148,\ j\ge0,\ (a,b)=(18,29)$ | Optimum $36+148j$ in at most four grids. At $j=2$ the joint sample test allows 333 but the span of a tile excludes it. | [Proof](turns.tex) · [Lean](lean/ArcExample.lean) · [Tests](test_turns.py) |
| $H<4b,\ W\ge80(a+1)ab$ | Exact polynomial-time decision, including the two-band case. All widths with $H<4b$ have an algorithm with bit cost $2^{\mathrm{poly}(a)}L^{O(1)}$. | [Theorem 1.1](four-heights.tex) · [Two-band verifier](two_band.py) · [Tests](test_two_band.py) |
| $a<b\le\min(W,H)$ | A necessary test in ten integer variables. For every $j\ge0$ the board $(105+84j)\times45$ holds exactly $55+45j$ tiles of size $7\times12$. | [Theorem 3.1 and Proposition 3.2](four-heights.tex) · [Projection](sample_peaks.py) · [Lean](lean/TwoBandExample.lean) |
| $4\le a<b$, $H\ge H_0$ and either $W\ge30ap$ or $W\ge H_0,\ WH\ge400ap^2$ | The two bar bounds and the area congruence suffice. Exact optimization and direct access in polynomial bit time. | [Theorem 1.1](long-strips.tex) · [Certificates](coordinated.py) · [Tests](test_coordinated.py) |
| $a\ge5,\ b\equiv1\bmod a$, $Q=3a-4+ia$ for $i\ge0$, $(W,H)=(Qb+1,(3a-4)b+3)$ or $(Qb+3,(3a-4)b+1)$ | Optimum waste $p+3$ in at most 14 grids, while the bar and area tests allow waste 3. | [Proposition 3.4](long-strips.tex) · [Grids](three_cells.py) · [Lean](lean/README.md#long-strips) |
| $a<b$, $K=D_b$ | Uniform decision and grid construction in $2^{\mathrm{poly}(a)}L^{O(1)}$ bit time. | [Theorem 1.1](bar-equality.tex) · [Decision](equality.py) · [Mixed strip](mixed_strip.py) |
| Shorter compacted wall at distance at least $a^3$ from $b\mathbb Z$ | All counts in the same time bound, with $\mathrm{poly}(a)$ grids in an optimum. | [Theorem 1.2](bar-equality.tex) · [Long strips](distant.py) · [Tests](test_distant.py) |
| $a=3$ | Explicit optimum for all inputs, including both walls exponential in $L$. For $b>3$ the bar bound holds with equality from $5b$ in both axes. | [Theorems 1.1–1.3](short-three.tex) · [Construction](side_three.py) · [Tests](test_side_three.py) |
| $a<b\le\min(W,H)$ | A necessary test for the requested count from four kinds of intersections. Polynomial bit time even when a sample has exponential size. | [Section 2](short-three.tex) · [Sample test](samples.py) · [Tests](test_samples.py) |
| Fixed normalized shorter tile side $a$ | Each fixed value gives a polynomial-time optimization problem. The width period $ab$ holds for $W\ge Q(a)b$ for all heights. | [Finite basis](fixed-side.tex) · [Lift](stretch.py) · [Lean](lean/FixedSide.lean) |
| At most $k$ grids, $a<b$ | Templates of $O(k\log(2ak))$ bits for at least $n$ tiles. The exact maximum within the cap takes $(2ak)^{O(k)}L^{O(1)}$ bit operations. | [Theorem 4.1](fixed-side.tex) · [Template verifier](grid_kernel.py) · [Tests](test_grid_kernel.py) |
| $2\le a<b$, $\min(W,H)\ge Cp$ and $WH\ge 5C^2ap^2$, $C=10^{10}$ | Exact optimum from two residue products and an area congruence. Counterexamples show why both scales occur. | [Theorem 1.1](pallet.tex) · [Arithmetic decision](large.py) · [Geometric replay](panel_replay.py) |
| $2\le a<b$, both lengths at least $10^{20}p$, area at least $(10^{20}p)^2(L_a+1)$ with $L_a$ the bit length of $a$ | Barnes’s bound decides every count below $\lfloor WH/p\rfloor$. At the area floor a further condition depends on $K$. An infinite family shows that the last tile can fail. | [Section 17](pallet.tex) · [Arithmetic](one_tile.py) · [Matched dissections](paired.py) |
| A packing with $t$ rectangular pieces of waste | At least as many tiles in $O((t+1)^{39})$ grids. Taking $t=K$ gives a parameterized algorithm and polynomial-bit certificates when $K$ is polynomial in $L$. | [Theorem 1.2](pallet.tex) · [Coordinate collapse and grid verifier](cyclic.py) |
| $q=1+\lfloor W/b\rfloor+\lfloor H/b\rfloor$ | An optimum in $O(q^7)$ grids and fixed-parameter tractability in $q$. The number of tiles can be exponential even for small $q$. | [Theorem 1.3](pallet.tex) · [Two sweeps](sweep.py) |
| Any two wall lengths at least $b$ | In polynomial bit time the difference between the computed upper bound and a packing is at most $2\lfloor\min(W,H)/b\rfloor$. Sharper bounds from two floor functions are sometimes zero even for exponentially many layers. | [Section 23](pallet.tex) · [Layer certificates](farey.py) · [Tests](test_farey.py) |
| $\min(W,H)<4b$ | Within one tile. Exact below $3b$, and also for a compacted short wall between $3b$ and $4b$ with a filling sum using zero, one or three long sides. | [Sections 23–26](pallet.tex) · [Interval and verification](four.py) · [Tests](test_four.py) |
| $\min(W,H)<3b$ or $a\le2$ | Exact optimum in polynomial bit time. A bounded number of grids suffices. The strip proof uses the three possible coefficients of $b$ in a filling sum. | [Section 22](pallet.tex) · [Strip solver](three.py) · [Two by odd](two.py) |
| $W\ge H=b+\alpha a$, $g=\lfloor\alpha a/b\rfloor\ge1$, $g(a-(b\bmod a))<a$, $2\le a<b$ | Exact optimum from paths on column residues and a convex hull of floor values. Three runs of path lengths suffice, even if $g$ is exponential. | [One vertical band](three.py) · [Floor and geometry tests](test_three.py) |
| $W\ge H=h b+\alpha a$, $0\le\alpha a<b$, with the floor condition in Section 22 | Exact optimum for an arbitrary number of bands. A change of heights gives the upper bound. The verifier checks counts on a bounded number of runs. | [Layer solver](three.py) · [Replay](test_three.py) |
| Long strips satisfying the two column inequalities in Section 21 | A walk between full columns decides whether the last tile fits. The construction gives the grid at a specified move, part and run. | [Exchange schedules](exchanges.py) · [Tests](test_exchanges.py) |
| $(w-1)b\le W$, $(h-1)b\le H$ with $w=\lfloor W/a\rfloor$, $h=\lfloor H/a\rfloor$, $a<b$ | The optimum is one of two consecutive counts when the full grid fails. Section 20 gives exact tests for subcases and indexed constructions. | [Staggered regions](stagger.py) · [Tests](test_stagger.py) |
| Each length has at most one filling sum $ia+jb$ with $i,j\ge0$, and either $0<K<a$ or both bar bounds equal the positive waste | A necessary and sufficient six-integer cyclic array. Its indices permit direct access to any grid. | [Theorem 1.4](pallet.tex) · [Array verifier](cyclic.py) · [Formal scope](lean/) |
| Only one length has at most one filling sum, with the same waste conditions | For a fixed height and fixed signed residues the bounds leave at most one possible width undecided. The two-layer test and a path count give exact answers there for further families. | [Sections 10–11, 19](pallet.tex) · [Bands](bands.py) · [Crossing table](crossing.py) · [Split arrays](layers.py) |
| $w=\lfloor W/a\rfloor,\ h=\lfloor H/a\rfloor,\ a<b$ | Exact test for $wh$ tiles. Exact at $wh-1$ if $w,h\ge2$, $(w-1)b\le W$ and $(h-1)b\le H$. An additional interval has an optimum formula. | [Section 12](pallet.tex) · [Balanced arrays](slots.py) · [Lean proof for $wh$](lean/FullGrid.lean) |
| $b\le H<p$, $H=\alpha a+\beta b$, and either $\beta=0$ or $\alpha a<b$ | Period $p$ in the width above $P(a)b$ for an explicit polynomial $P$. Some optimum has a list with $O(a^{119}L)$ bits. | [Section 13](pallet.tex) · [Core reduction and lifting](seams.py) |
| Positive signed products of equal area | The Euclidean construction can save periods in both dimensions for opposite signs. Grouping repeated cuts can reduce the required area by an unbounded factor. The paper also bounds the number of tiles in each orientation. | [Sections 14, 17–18](pallet.tex) · [Two-axis constructions](staircase.py) · [Groups](groups.py) · [Weights](weights.py) |
| $W\ge30p,\ H\ge3p$ with horizontal and vertical factors of a minimizing bar product modulo $b$ at least $12a,2a^2$ | Exact attainment of Barnes’s bound with a table of unequal bands. Any grid can be read without generating the table. | [Section 15](pallet.tex) · [Indexed runs](unequal.py) |
| $\min(W,H)\ge C'p$, $WH\ge512(C'p)^2\lceil\log_2(a+1)\rceil$, $C'=10^{13}$ | The optimum is within $\lceil82a/b\rceil$ tiles of Barnes’s upper count. An additional size and residue condition gives equality. | [Section 16](pallet.tex) · [Arithmetic bounds and geometric program](reservoir.py) |

## Below four long sides

A $105\times45$ board would lose just 21 squares at 56 tiles of size $7\times12$. Only four vertical counts need to be tested after summing two height inequalities. Of these, 28, 30 and 31 require too many hits on the columns spaced 12 apart. The remaining count 29 needs 27 horizontal tiles. Those would give 324 hits on columns spaced seven apart, where at most 322 are possible. Four grids attain 55. The [same argument in Lean](lean/TwoBandExample.lean) and an extra tiled strip work after adding any multiple of 84 to the width.

The [two-band construction](two_band.py) deals with a different class of boards. Its arithmetic upper bound applies at all widths of at least $b$ when $H=2b+Na$ and $b<Na<2b$. For instance, a $15890\times40$ board holds exactly 9,629 tiles of size $6\times11$. The residue test for the vertical count must distinguish odd negative corrections. Testing just a correction of one would accept an impossible extra tile. See the [diagram and proof](https://nazeeh111.github.io/research/pallet-loading/#two-bands) and [verification record](verification.md#below-four-long-sides).

## Variable long side

Let $r=W\bmod b$, $t=H\bmod b$ and $D_b=\min(rt,(b-r)(b-t))$. An attainable count need not attain the bound $D_b$. On a $54\times49$ pallet with $4\times11$ tiles, 60 would leave exactly $D_b=6$ cells empty. In that case a full column would contain three vertical tiles. In a column with a vacancy, the vacancy's row residue occurs four times and each vertical tile meets one of those rows. So every column has at most three vertical tiles. A smallest column class modulo four gives room for at most $13\cdot3=39$ of them. Counting the horizontal tiles on a full column sample forces 40 vertical ones. [Nine grids](signed_bands.py) pack 59. The same argument proves an exact optimum of $4617p+5769$ for $4\times1027$ tiles on $(4108p+5134)\times4617$, for every integer $p\ge0$.

[Theorem 1.1](bar-equality.tex) decides $K=D_b$ on the normalized pallet. At such equality the gaps occur in a product of two residue sets. One can remove entire groups of rows and columns along a full sample, even when the endpoint map reverses order within a unit interval. A signed sum of indicators proves that the surviving tiles still fit. A second reduction shortens only one tile orientation. It matches cuts on the shortened strip after lengthening selected columns independently on the two sides of a join.

[Theorem 1.2](bar-equality.tex) uses the shorter wall after replacing each length by its largest filling sum $ia+jb$ with $i,j\ge0$. This promise does not depend on $n$. On sufficiently long strips with the stated filling sum conditions, [the arithmetic test](distant.py) checks the exact optimum without generating the sequence of band exchanges. The [replay examples](verification.md#variable-long-side) include both an exponential number of exchanges and a change of scale across both axes.

The time bounds depend on the numerical value of $a$. A short certificate for arbitrary binary $a$ and arbitrary waste remains missing. With extra waste a table of vacancy counts may have no full sample. Shortening across a vacant unit cell can give it negative length, invalidating the partition proof.

## Short side three

On a $62\times62$ board, 98 tiles of size $3\times13$ would leave 22 cells empty. Each of the 100 choices of two residues from 0 through 9 selects five columns and five rows modulo 13. For some choice the 25 intersections would all be occupied.

Count the tiles using a long side on each of the ten lines. Those ten counts must add up to 25. A line with $i$ long sides has room for at most $20,16,12,7,3$ short sides for $i=0,1,2,3,4$ respectively. Summing the supporting bound $21-9i/2$ gives at most $97.5$ short sides. Every tile contributes exactly once. The [ten-grid packing](verification.md#short-side-three) attains 97.

The [construction](side_three.py) uses four rectangles around a gap above the threshold. Below it, the algorithm also uses stacks and exchanges of rows with columns. The upper bounds in Sections 2 and 3 explain when the last tile is lost. [Lean](lean/ThreeSquares.lean) proves feasibility on the example for exactly the requests up to 97.

## A fixed short tile side

For each positive $a$, there is one constant $M(a)$ such that **every** instance with normalized short tile side $a$ has an optimum using at most $M(a)$ grids. This holds even when both normalized walls, the other tile side and the count are exponential in the input length. [Lean checks the equivalence on the original dimensions](lean/FixedSide.lean). A finite list suffices to optimize in polynomial bit time for each fixed $a$. The proof does not tell us how to recognize a complete list as $a$ varies.

For example, on a $37\times30$ pallet, three grids of $3\times8$ tiles leave a $5\times6$ hole. Increase the long tile side to $b=8+3m$. There is a packing on every
$((4+3i)b+5)\times((3+3j)b+6),\qquad i,j,m\ge 0,$
with the same 30 vacant cells. For $m\ge1$ this proves optimality by area. The first increase gives 57 tiles on $49\times39$ in place of 45. [The replay](verification.md#changing-the-long-tile-side) also uses a long side with 2,050 bits.

The proof sorts boards by a residue table for the vacant cells. A change of tile length preserves the vacancy formula whenever each growing residue class has an uncharged position. Bounded excess and Dickson's lemma reduce the task to finitely many starting layouts. The width period $ab$ then holds beyond width $Q(a)b$ for every height, with increment equal to the greatest usable height.

For a prescribed grid cap $k$ there is an explicit [compression and verification algorithm](grid_kernel.py). For distinct sides use a template of $O(k\log(2ak))$ bits, independent of $W,H,b$. Its best expansion can be checked in polynomial time in the input and template lengths. [Tests](test_grid_kernel.py) include an optimum where the allocation depends on a previous change on the other axis. The [cyclic examples following Theorem 1.4](pallet.tex) explain why a bound by polynomially many explicit grids would fail in general.

## The last tile in a short strip

The two wall lengths and the tile sides go to [`packing_bounds`](four.py). It returns an upper bound and a packing. Compare the requested fifth integer with the two endpoints. An upper bound by itself supplies no placement.

```python
from four import packing_bounds, optimum, verify_plan
from classify import classify

for args, expected in [((37, 30, 3, 8), 45), ((81, 27, 5, 7), 62),
                       ((830, 113, 12, 29), 269)]:
    upper, plan = packing_bounds(*args)
    assert upper == optimum(plan) == expected
    assert verify_plan(*args, expected, plan)
    assert not verify_plan(*args, expected + 1, plan)
    assert classify(*args, expected + 1).result == "NO"
```

A 37 × 30 board has space by area for 46 tiles measuring 3 × 8. This would require 28 vertical tiles. Every column in a full five-column class contains zero or three vertical tiles. One of those columns must consist entirely of horizontal tiles. That forces a horizontal tile in every row, cutting the vertical limit in a three-row class to 27. The displayed lower count of 45 is attained by three grids.

For 81 × 27 with tiles 5 × 7 the last tile fits. Two opposite groups and a change of heights give 62 tiles in twelve grids. On 830 × 113 with tiles 12 × 29 the groups share a row of twelve vertical tiles. [The one-band routine](one_three.py) handles both cases in time polynomial in the binary input. [The height transformation](lean/AxisChange.lean) has a Lean proof.

The classification of short strips uses the largest filling sum $ia+jb$ at most each wall length. Between $3b$ and $4b$, the [integer-height construction](integer_height.py) handles $j=0$, the one-band routine and the earlier [path construction](three.py) handle $j=1$, and [the three-band criterion](farey.py) handles $j=3$. Only a wall requiring $j=2$ can leave the [two-band bounds](two_three.py) one tile apart. For $a=3$ the new algorithm closes this last gap. These routines work with normalized grid coordinates.

## One strip, two decisions

On a $32 \times 26$ pallet the area permits 25 tiles of size $3 \times 11$. The exact optimum is **24**. The code below checks the count, validates the geometry from the parameters and tests the next count. It does not loop over the slots.

```python
from three import optimal_strip, optimum, verify_strip
from classify import classify

plan = optimal_strip(32, 26, 3, 11)
assert optimum(plan) == 24
assert verify_strip(32, 26, 3, 11, 24, plan)
assert classify(32, 26, 3, 11, 25).result == "NO"
print(plan.grid_at(2))
```

For a taller strip, the floor condition uses $D=\lfloor b/a\rfloor$. For one fixed $\sigma$ equal to zero or one, $\lfloor jb/a\rfloor=Dj+\lfloor\sigma j/2\rfloor$ must hold for $0\le j\le h$. The parity tests in [three.py](three.py) require only the largest indices of each parity. The height change and the physical packing are proved separately. The [earlier strip algorithm](strip.py) and the [triangle test](triangle.py) remain available.

## Running the other tests

To try the polynomial-time tests on the original five integers, run the following from this directory.

```sh
python3 classify.py 38 37 8 7 25
python3 classify.py 531 124 13 24 211
python3 classify.py 165 132 9 13 186
python3 classify.py 68 67 7 5 130
python3 classify.py 404 146 11 20 268
python3 classify.py 1330 1215 31 25 2085
python3 classify.py 1152 738 35 22 1104
python3 classify.py 10707 6305 153 56 7879
python3 classify.py 311 301 13 15 480
python3 classify.py 14 13 3 4 15
```

The first three return **YES** using a cyclic array, Euclidean exchanges and staggered bands respectively. The split array gives a positive answer for 1,104 tiles. The final three cases return **NO**. The command returns **UNKNOWN** when no implemented proof decides the input. [Verification](verification.md) explains the tests, including direct replays and which mathematical algorithms have no search implementation here.

For the one-tile test, write $D_m=\min(rs,(m-r)(m-s))$ with $r=W\bmod m,s=H\bmod m$. Choose the least $k_*\ge\max(D_a,D_b)$ congruent to $WH$ modulo $p$. The count must satisfy $K\ge k_*$. In the stated range this suffices for every count strictly below the area floor. Even the area-floor count fits under the stronger area hypothesis $(10^{20}p)^2(L_a+\lceil p/K\rceil)$ when $K>0$ and the lower bound is satisfied. Zero loss with $k_*=0$ is a tiling case there. The constants are generous, so a failed size test alone says nothing about smaller pallets.

The missing theorem is a bit-polynomial bound on a checkable description for **every** YES instance, or an applicable contrary classification. The [separated-vacancy family](separated-vacancies.md) shows why a general bound on ordinary grid lists is impossible. Recursive and cyclic descriptions can certify instances on which such lists fail. Completeness across all inputs remains unresolved.

Nazeeh Abdul-Hadi selected the binary decision problem, directed the investigation and specified its verification and publication criteria. OpenAI Codex conducted the literature search, developed the arguments and examples, wrote the software and formalization, and performed the computational checks. We make no priority claim for the restricted results.

## Earlier restricted results

The original two-integer certificate is complete on the promise $\min(A,B)<a+b$ in the original units. At equality a five-by-five pallet already defeats that certificate. Independent row and column counts can also fail. The new strip theorem allows additional overlaps of opposite orientations in projection.

## Width reduction and fractional certificates

**An arbitrarily long pallet has a bounded-width core.** After dividing by the tile-side gcd and rounding down, the maximum tile count is exactly the core optimum plus a computable credit for repeated full strips. When both orientations fit, the core area is polynomial in the numerical short pallet side. This proves NP membership on any promise that bounds that side by a fixed polynomial in the total input bit length, even with an exponentially long pallet. The key invariant records where the tiles in a full column started, modulo their widths. Matching reduced phase words let us rebuild a long fully occupied run after removing one period. [Period theorem, explicit threshold and verification](phase-peeling.md)

**A packing of fractional weight $n$ can exist when $n$ whole tiles do not fit.** For every $k\ge0$, the $4\times5$ placement LP on a $22\times(32+20k)$ pallet gives $35+22k$ against the integer optimum $34+22k$. The optimum LP weight even requires partially covered unit cells: a whole-cell vacancy pattern would force incompatible tile counts across row residues modulo four and five. Letchford and Amaral reported the seed. This investigation supplies an explicit fractional witness, a counting proof for the infinite family, and an independent finite-state replay. [Fractional gap and whole-cell vacancy proof](fractional-gap.md)

**A verifier can check overlapping descriptions by counting incidences.** Signed affine images of fixed-dimensional lattice polytopes admit a polynomial-time packing test using first and second moments. This also covers bounded-index rational generating functions with integer coefficients. By contrast, comparing two supplied translated-copy DAGs for disjointness is coNP-complete even for unit tiles. The hardness result has the two layouts as input. The missing NP theorem for pallet loading is that some polynomial-size checkable description exists for every feasible five-integer input. [Verifier and reduction](succinct-verification.md)

**A noncommutative boundary test reduces to arithmetic.** Keeping all tile and vacancy factors positive in the free group characterizes packing exactly. Killing the tile boundary relators first reduces the positive vacancy equation to the two bar-waste bounds and the area congruence. A different relaxation based on stable commutator length also passes on a NO instance: a $13\times13$ pallet cannot hold fourteen $3\times4$ tiles, but an explicit degree-two surface meets the normalized Euler-characteristic threshold. [Group theorem and surface certificate](tile-group.md)

For a **specified single vacant cell** and coprime tile sides of at least two, the stronger fractional exact-cover test does lift to an ordinary packing. A residue test locates the four edges relative to the vacancy, and a four-part construction tiles the rest with at most eight grids. It gives a polynomial-bit-time decision for the corresponding unspecified-hole promise. [Criterion and constructor](one-vacancy.md)

Nazeeh Abdul-Hadi directed this continuation toward a general classification and independent experiments. OpenAI Codex carried out the literature check, mathematical arguments, programs, formalization and review. The [exact formulation in TOPP](https://topp.openproblem.net/p55) and [Marenco's 2026 paper](https://doi.org/10.1016/j.disopt.2025.100927) still describe unrestricted NP membership as open. The results here are partial.

## Results of the second investigation

**Explicit blocks can require exponential space.** There are optimal instances on which every list of rectangular homogeneous grids and every rectangular partition of the unused area needs exponentially many entries in the input bit length. The lower bound holds for real placements. An explicit recursive packing of those very instances has only logarithmically many distinct parts in the number of vacancies. For example, a 17-part certificate packs 350,527 tiles of size $18\times19$ on a $10{,}675\times11{,}230$ pallet. All 16 unused cells must lie in different rows and columns in any optimal integer packing. [Proof, certificate and checks](separated-vacancies.md)

**All additive equality tests can miss a NO instance.** The exact optimum for $3\times4$ tiles on a $14\times(12j+1)$ pallet is $14j$ for $j\ge1$. A signed covering with net count $14j+1$ stays inside the pallet and avoids the proposed holes. Testing the individual rows forces a negative count of tile starts in any putative unsigned packing. [Proof and signed witness](separated-vacancies.md#can-both-residue-tables-certify-a-packing)

**A hardness reduction must use large counts.** A polynomial-bit-time transformation preserves the answer and $n$, with tile sides at most $2n$ and pallet sides at most $2n^2$. Composing a SAT reduction having only polynomial target counts with this normalization and unary encoding would give a sparse NP-complete language. By Mahaney's theorem that would imply $\mathrm P=\mathrm{NP}$. This rules out one kind of hardness construction under the usual assumption. It provides no exclusion of NP membership. [Proof, implementation and tests](normalization.md)

**Why the large-pallet theorem leaves a gap.** Barnes gives an exact waste formula when both pallet dimensions are sufficiently large relative to a fixed coprime tile shape. For fixed sides this combines with the bounded-height algorithm below to give polynomial bit time: the finitely many smaller heights incur a shape-dependent constant. The following family tests a possible uniform argument in which one would use the Barnes bound whenever the count is too large to list. Let $k=2^t\ge2$, $a=k+2$, $b=k+1$, $A=ka$ and $B=(k+1)a-1$. The grid packs $k(k+1)$ tiles. Binning each lower-left coordinate by division by $b$ gives only $k$ horizontal and $k+1$ vertical bins for tile anchors, since $A<(k+1)b$ and $B<(k+2)b$. Two tiles in the same bin pair overlap, so the grid is optimal. For side $a$ the bar-packing waste bound is zero because $a\mid A$. For side $b$, both pallet residues are $b-1$, giving a bound of one vacant cell. The combined Barnes upper bound is $\lfloor(AB-1)/(ab)\rfloor=k(k+1)+k-1$. The count is exponential in the bit length while the bound is loose. The shape also attains the componentwise smallest dimensions preserving all original fitting-sum comparisons: these force $a'>b'$ by the tests of $(k+1)b'$ and $(k+1)a'$ against $B'$, and $k a'\le A'<(k+1)b'$. Thus $b'\ge k+1$, $a'\ge k+2$, $A'\ge ka'$, and $B'\ge ka'+b'$ from the fitting sum at $B$. This counterexample addresses the proposed dichotomy; its own grid has a short description. [Barnes](https://doi.org/10.1016/0012-365X(79)90115-8) · [Bar bounds](https://doi.org/10.1016/S0377-2217(00)00163-6) · [Minimum-size instances](https://doi.org/10.1016/j.ejor.2006.03.009)

The full question still requires a representation theorem for every feasible input or a hardness argument powerful enough to exclude NP under explicit assumptions. The experiments distinguish flat lists, reusable subpackings, signed covers and positive packings. They supply neither universal representability by a short recursive derivation nor a computation encoded by the five integers. Nazeeh Abdul-Hadi directed this renewed investigation toward complete-resolution strategies and independent checks. Codex developed the constructions, proofs, programs and formalizations, and conducted the literature and computational checks.

## Which problem is open?

The inputs are five positive integers in binary. A placement may use arbitrary real coordinates and either orientation. Edges may touch. A packing of at least $n$ tiles gives one of exactly $n$ by deletion. Write $L$ for the total number of input bits.

The Open Problems Project identifies precisely these two orientations and the compact multiplicity. Its editors flag erroneous earlier claims of hardness and membership. A February 2026 article likewise describes NP membership as unsettled for the manufacturer's problem. Searches for pallet loading, high-multiplicity packing, binary certificates and recent complexity results found no resolution of this formulation. [TOPP 55](https://topp.openproblem.net/p55) · [Column (and row) generation algorithms for the pallet loading problem](https://doi.org/10.1016/j.disopt.2025.100927)

There are exact results with important additional hypotheses. The perfect-tiling criterion of de Bruijn and Klarner applies when $nab=AB$. Barnes determines optimal waste for sufficiently large pallet dimensions relative to a fixed coprime tile shape. TOPP also records a polynomial result for guillotine patterns. None supplies a uniform short witness on the full domain. [Bower and Michael, Corollary 6](https://doi.org/10.37236/1848) · [Barnes](https://doi.org/10.1016/0012-365X(79)90115-8) · [TOPP 55](https://topp.openproblem.net/p55)

A recent instance-specific result certifies that 1,038 A10 sheets fit on A0 paper and that this is optimal. Its construction and upper bound concern those fixed dimensions. [Friedrich, FUN 2026](https://doi.org/10.4230/LIPIcs.FUN.2026.18)

## Discretization and the explicit witness

For each tile, floor both coordinates of its lower left corner, retaining its orientation. Each pair was separated on some axis, for example $x_i+w_i\le x_j$. Because $w_i$ is integral, $\lfloor x_i\rfloor+w_i\le\lfloor x_j\rfloor$. The same argument preserves pallet bounds and the other three separation alternatives. An integer packing is itself a real packing. Thus finite grid search is complete.

A list of all orientations and coordinates has $O(nL)$ bits. Pairwise separation and containment require $O(n^2 L)$ bit operations with direct integer comparisons and additions (or polynomial time in the list size on a sequential tape). This gives a nondeterministic $2^{O(L)}$ time bound, and ordinary NP verification on any promise $n\le\mathrm{poly}(L)$ with a fixed polynomial. Taking $(A,B,a,b,n)=(2^t,1,1,1,2^t)$ shows exactly where the unrestricted list bound fails.

## Two column counts suffice on a thin pallet

Exchange the pallet axes so $B\le A$. Set $u=\lfloor B/b\rfloor$ and $v=\lfloor B/a\rfloor$. If $B<a+b$, feasibility is equivalent to the existence of nonnegative integers $p,q$ satisfying

$$ ap+bq\le A,\qquad up+vq\ge n. $$

**Construction.** Use $p$ columns of width $a$ with $u$ tiles per column and $q$ columns of width $b$ with $v$ rotated tiles per column. Delete any surplus. Each count needs at most $O(L)$ bits, and the two displayed comparisons take polynomial bit time.

**Completeness.** Project the open interiors of the tiles onto the horizontal axis. Intervals from different orientations cannot intersect. A vertical line through such an intersection would have to accommodate disjoint open intervals of lengths $a$ and $b$. Consequently each connected component of the union of the projected open intervals contains only one orientation. It is harmless if two components meet at an endpoint in their closures.

In a component of length $W$ with tile width $w$ and height $h$, at most $t=\lfloor B/h\rfloor$ intervals contain any one point. Assign the intervals, ordered by left endpoint, to tracks whose preceding interval has ended. Starting an interval when all $t$ tracks are occupied would give $t+1$ intervals containing a point just to the right of its left endpoint. Thus $t$ tracks suffice. Each track holds at most $\lfloor W/w\rfloor$ disjoint intervals of length $w$. Charge $\lfloor W/w\rfloor$ columns to this component. Their aggregate width is at most $W$, and their capacity covers the component's tiles. Summing over components gives the two inequalities, even if the original tiles were staggered.

**Polynomial-time decision.** The inequalities form a two-variable integer program, so Lenstra's theorem applies directly. The included standard-library implementation counts feasible lattice points without an ILP dependency. It first checks whether $q=0$ suffices. If that fails and $v=0$, there is no solution. Otherwise, for $0\le p\le\lfloor A/a\rfloor$, the lower bound $(n-up)/v$ is positive. Restrict $p$ to the integer interval where this lower bound is at most $(A-ap)/b$. For each such $p$ the number of admissible $q$ equals

$$1+\lfloor(A-ap)/b\rfloor+\lfloor(up-n)/v\rfloor.$$

The count is nonnegative, so its sum detects feasibility. To sum a linear floor over $0\le i<N$, extract integer quotients of slope and offset first. For residual slope $0\le s<m$ and offset $0\le c<m$, put $sN+c=mQ+R$, $0\le R<m$. Count pairs with $1\le j\le(si+c)/m$ by summing over $j$ instead. For $s>0$ this gives $\sum_{k=0}^{Q-1}\lfloor(mk+R)/s\rfloor$ (take $k=Q-j$); when $Q=0$ or $s=0$ the sum is zero. The new modulus follows the Euclidean algorithm, giving $O(L)$ iterations. Counts, products and partial sums have $O(L)$ bits since their magnitudes are bounded by fixed powers of the input magnitudes. [Lenstra](https://doi.org/10.1287/moor.8.4.538)

**The threshold matters.** For $(A,B,a,b)=(5,5,2,3)$ the column inequalities give capacity at most three. Four tiles fit, with lower-left corners and sizes $(0,0;3,2)$, $(3,0;2,3)$, $(2,3;3,2)$ and $(0,2;2,3)$. The unit square at the center is vacant. Thus replacing the strict inequality by a weak one would give a false answer.

## An exact algorithm parameterized by normalized pallet height

Let $g=\gcd(a,b)$. Divide all coordinates and lengths by $g$, then floor each tile's scaled coordinates. The scaled tile sides are integers, so the discretization argument still applies, and the scaled pallet sides can be rounded down. Conversely any packing in that integer pallet scales back into the original. Let $W\ge h$ be the resulting pallet dimensions. If $h=0$, no tile fits. If a normalized tile side exceeds $h$, at most one orientation fits. For a feasible orientation $(w,d)$, the track argument above applied over the whole width bounds the count by $\lfloor W/w\rfloor\lfloor h/d\rfloor$, attained by a grid.

Otherwise both tile sides are at most $h$. Sweep the $W$ unit columns. At the beginning of each column store, for each of the $h$ rows, how many consecutive cells starting here are reserved by a previously started tile. There are at most $S=(h+1)^h$ states. Scan rows in order. In a free cell either leave it unused or start a tile of either orientation with its bottom edge here, provided all its rows are free and in bounds. Reserve those rows for the tile width. Skip occupied cells, then subtract one from each positive reservation to obtain the next state. A transition's weight counts the starts. Keep the greatest weight when several choices give the same transition. Future legal starts depend only on the new reservations.

An integer packing gives a walk by scanning its left edges. Conversely a walk beginning with zero reservations builds a packing by induction: it starts tiles only on free rows and protects their full widths. Requiring zero reservations after column $W$ enforces the right boundary. Hence the optimum is the maximum weight of a length-$W$ walk from zero to zero. Compute this by repeated squaring with maximum and addition in place of addition and multiplication; an absent edge has weight $-\infty$. Each weight for a walk of the required lengths has $O(L)$ bits. Enumerating transitions costs at most $S3^h\,\mathrm{poly}(h,L)$, and dense powering takes $O(S^3\log(W+1))$ arithmetic operations. The total bit time is polynomial in $S$ and $L$. In particular this is a uniform polynomial-time decision method on any promise $h\log(h+1)\le C\log(L+1)$ for fixed $C$. A binary input can have exponentially large $h$, which prevents this estimate from giving a general NP upper bound.

## Why two sets of slice counts do not suffice

For an integer packing, count horizontal and rotated tiles intersecting the interior of each unit column, and likewise for each unit row. Each profile must respect the slice length. Its aggregate incidences must also agree with the proposed number of tiles of each orientation multiplied by the corresponding tile width or height.

High-multiplicity one-dimensional bin packing with a fixed number of sizes admits polynomial algorithms on binary inputs. Applying that result to individual slices would still require a proof that their solutions can be joined into rectangles. [Goemans and Rothvoß](https://arxiv.org/abs/1307.5108)

Take a $13\times7$ pallet with six $2\times5$ tiles and three $5\times2$ tiles proposed. The following lists pass all these checks. Entries are ordered by the proposed orientations.

| Slice | Profiles with multiplicities | Aggregate incidences |
| --- | --- | --- |
| Columns | 12 copies of $(1,1)$ and one $(0,3)$ | $(12,15)$ |
| Rows | 6 copies of $(4,1)$ and one $(6,0)$ | $(30,6)$ |

Yet nine tiles are impossible. Color unit cells by $(x+y)\bmod5$, starting at $(0,0)$. The five color counts are $18,19,19,18,17$. Each tile consumes two cells of every color. Discretization extends this obstruction to real placements. Eight tiles fit in two horizontal bands containing six upright tiles and two rotated tiles.

In fact the gap persists for $(13+10k)\times7$ for every nonnegative $k$. Append $k$ fully tiled $10\times7$ strips, each with five upright tiles in a band of height five and two rotated tiles in a band of height two. Concatenating the strip profiles with the original proposed profiles adds the column lists and adds row counts componentwise. The relaxed count is $9+7k$. Every strip adds exactly 14 cells of each color, so the true optimum is $8+7k$. This counterexample concerns the stated marginal conditions. Additional geometric constraints can distinguish the two situations.

## A remaining certificate route

Consider a certificate with polynomially many families of locations. In each family the orientation is constant, the indices range over a product of finite integer intervals, and the two coordinates are integer affine functions of the indices. Suppose a universal constant bounds the number of indices per family, and all coefficients and endpoints have polynomial bit length. Products of interval sizes give the proposed count, and coordinate extrema verify containment. For two families, overlapping interiors amount to four strict linear inequalities in the two index tuples. With integer coordinates they become weak integer inequalities. Within one family also require distinct tuples, splitting into one inequality for each choice of a differing coordinate and its sign. In fixed dimension these feasibility tests take polynomial time by Lenstra's theorem. This verifies a proposed description, including injectivity, without expanding it.

The missing step is a uniform theorem supplying such descriptions (or another polynomially verifiable witness) for every YES instance. A fixed tile shape, a finite set of experiments, an explicit placement ILP, and even an exponential lower bound for a particular witness format cannot settle that step. No complexity-theoretic exclusion of NP membership follows from the obstructions here.

## Reproduction

The two original entry points are `thin.thin_feasible(A, B, a, b, n)`, which enforces the thin-pallet promise, and `frontier.frontier_maximum(A, B, a, b)`, which accepts unrestricted dimensions and is practical for small normalized height. For example, `frontier_maximum(5, 5, 2, 3)` returns 4. From this directory run the checks below with Python 3.10 or later.

```sh
python3 -m unittest -v
python3 profile_gap.py
```

The tests compare the thin solver with a cell-mask placement search for pallet dimensions through 7 and tile dimensions through 5, check signed floor sums against direct summation, and exercise the equality counterexample and a thousand-bit count. The frontier solver is separately compared with exhaustive placements through width 7 and height 4, a scaled pinwheel instance, and large binary dimensions. The profile script checks both marginal lists, the color counts and eight explicit placements. The proofs above provide the universal statements.

## Lean 4 verification scope

[The formal guide](lean/README.md#packing-predicates-used-below) connects the real packing predicate to the grid, chain, scaling, sampling, hole and word verifiers. [The cost theorem](lean/README.md#binary-verification-cost) bounds the register charge for every word, including rejected ones, by a constant times the sixth power of the combined bit length plus one. In one [explicit family](lean/KernelQuartic.lean), every word accepted by this verifier needs at least $1682K^4$ bits even though [three grids](lean/KernelTriple.lean) suffice. A lower bound for this word format leaves other representations open.

[StackConclusion](lean/StackConclusion.lean) verifies the packing implications for modular inverses of at least two and checks the short-side color test. [BackwardSteps](lean/BackwardSteps.lean) gives a second construction and the exact count 2,598. [MixedVisits](lean/MixedVisits.lean) proves the charge for repeated visits under explicit sample hypotheses. The [scope note](lean/README.md#mixed-vacancies) separates these results from the geometric steps still proved on paper.

[FoldedGrids](lean/FoldedGrids.lean) proves the decision in the staggered construction with unbounded period counts and returns. [PeriodProfiles](lean/PeriodProfiles.lean) checks the line capacities. [StaggeredChecks](lean/StaggeredChecks.lean) gives direct applications at the original real-placement predicate. [Formal scope](lean/README.md#staggered-grids)

[LayerCertificate](lean/LayerCertificate.lean) checks that local interval comparisons suffice to combine lists of rectangles. [PairedExamples](lean/PairedExamples.lean) proves exact optima for all counts and all $z\ge0$ in two families with a variable long side. [Formal scope](lean/README.md#paired-crossings)

[AffineLayout](lean/AffineLayout.lean) verifies records of grids and staircases for all values of a parameter. [FiveMoves](lean/FiveMoves.lean) and [SevenMoves](lean/SevenMoves.lean) use these records to prove exact decisions in six families. [Formal scope](lean/README.md#successive-crossings)

[Blocks](lean/Blocks.lean) combines packings by substitution. [FourMoves](lean/FourMoves.lean) proves the exact decision of Proposition 7.1 in [Horizontal ranks](horizontal-ranks.pdf) for every requested count. [Formal scope](lean/README.md#horizontal-ranks)

[LongMultiples](lean/LongMultiples.lean) proves the interval for [multiples of the long side](long-multiples.pdf). [StepRun](lean/StepRun.lean) and [Returns](lean/Returns.lean) prove equality under the staircase conditions, including the optima 1,178 and 4,658. [Formal scope](lean/README.md#multiples-of-the-long-side)

[CapacityRange](lean/CapacityRange.lean) proves the one-tile interval for the line capacities in (1) of [the paper](one-change.pdf). [TwoSplit](lean/TwoSplit.lean) proves the exact result for the 17-grid family. See the [formal scope](lean/README.md#one-change-in-each-line-capacity) for the boundary between Lean and the written proofs.

[ZeroColumns](lean/ZeroColumns.lean) proves Theorem 1.1 of the band movements paper, including the packing and the exclusion of one more tile. The general tests for two group sizes and for returns are written proofs.

[BarProgression](lean/BarProgression.lean) proves the two-way reduction on the original inputs. [LowVacancy](lean/LowVacancy.lean) and [NineGrids](lean/NineGrids.lean) prove the upper and lower bounds behind the nine-grid optimum. [BandAcceptance](lean/BandAcceptance.lean) includes the infinite families with tile sides $4,3+4k$ and $4,1027$. The two full algorithms and the complexity analysis have written proofs.

[FrameLarge](lean/FrameLarge.lean) proves the exact decision at and above the sharp threshold for short side three. [ThreeSquares](lean/ThreeSquares.lean) gives both infinite families just below it. [ThreeProjection](lean/ThreeProjection.lean) and [ThreeColumns](lean/ThreeColumns.lean) exclude the upper candidates in the exceptional cases. The remaining constructions and bit costs are proved in the [paper](short-three.tex).

[FixedSide](lean/FixedSide.lean) proves the uniform bound on grids for fixed normalized short tile side. [Normalize](lean/Normalize.lean) and [TightArray](lean/TightArray.lean) prove the cyclic criterion on the original input under the small-waste and bar-equality promises. [FullGrid](lean/FullGrid.lean) and [AxisChange](lean/AxisChange.lean) treat the maximum short-side grid count and the transfer of packings between dimensions. The template algorithm, width corollary and complexity estimates have written proofs. [Exact dependencies and exclusions](lean/README.md)

### Earlier formal results

Lean 4.19.0 with Mathlib checks that real and integer placements are equivalent for every finite family of integral side lengths with a prescribed orientation per item. The formal packing predicate uses containment and the four weak separation inequalities. Lean also checks the pairwise horizontal separation used in the thin proof and the base obstruction above: eight explicit tiles fit and nine would require 18 distinct cells of a color with only 17 cells. The impossibility theorem applies to arbitrary real coordinates. The development uses no `sorry` or problem-specific axioms. The track-counting argument, transfer algorithm, Python implementations, asymptotic time bounds and unrestricted NP question are outside the formal verification. [Lean source, dependencies and build instructions](lean/)

The continuation also formalizes the recursive layout family, its five-part partition, the residue table obtained from disjoint integral rectangles, and the table rigidity lemma. The real-coordinate lower bound on explicit lists and the complexity conclusions are prose proofs. [Exact formal scope](lean/)

</details>
