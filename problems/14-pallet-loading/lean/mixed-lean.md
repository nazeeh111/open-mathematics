# From four sides to two residue tables

The earlier [Lean development](cell-lean.md) proves the virtual row lemma, the equivalence of single coverage with the southwest tests for a fixed order, and the Boolean clause compiler. The following additional Lean 4 results address two geometric points of [the paper](../four-sides.pdf).

1. **If the corners, walls and two depth lists on each side are fixed, both tables of interior origins are fixed.** A prescribed vacancy mask is allowed. Even a side order with overlapping inward pieces can be used for the formal subtraction.
2. **If all boundary data and orders are fixed and there is no interior vacancy, the interior tiling is unique.** This states equality of the actual tile positions, including their orientations.

Both statements apply to integral four-sided windows with coprime lengths $2\le a<b$ and width and height strictly below $ab$. The area may depend on the numerical lengths. All theorems below are in `PalletLoading.Cells.Section`, except those on the type `Line` in `PalletLoading.Cells`.

## What is a table?

Give the coordinates of each tile by its lower left corner. A tile of width $n$ and height $m$ is counted at its start coordinates modulo $m$ horizontally and $n$ vertically. Use a separate table for each orientation. Two tiles in a window with prescribed vacancies can count toward the same entry.

[CellCompletion](CellCompletion.lean) describes a covering by listing whole tiles, the side data, and a nonnegative integer array of vacancies. Each cell has total coverage exactly one including any vacancy there. With the array identically zero, `Tiling.completion` converts the usual tiling predicate into this form. [CellShuffles](CellShuffles.lean) defines `SameBoundary`. Corresponding sides have the same fixed corner data and wall flags, and the same two lists of depths within the two kinds of contact. The competing interleavings can differ.

[CellInvariance](CellInvariance.lean) proves `Completion.same_slots` and its ordinary corollary `Tiling.same_slots`. They assert equality at every canonical pair of residues. The two interior tile lists need not be related in advance.

## Why the signed subtraction works

- [CellWeights](CellWeights.lean) counts cells using a product of two residue indicators. The contribution of a rectangle factors into its two one-dimensional interval sums. The test at $x$ actually counts cells at residue $x+n-1$ modulo $m$ to index a cyclic window by its **first** possible start. `interval_cycle` verifies this reversal.
- [CellShuffles](CellShuffles.lean) proves `tape_cost`. If a contact has length equal to the modulus, its interval has exactly one representative of the probed residue. Otherwise changing its order shifts its origin by multiples of the modulus. The proof splits the contributions of each side into two sums computed solely from its two ordered depth lists.
- [CellCounts](CellCounts.lean) shows that the ordinary tile orientation gives a two-dimensional cyclic sum of its start table. Each tile of the other orientation contributes exactly one to every entry.
- [CellCompletion](CellCompletion.lean) proves `same_fixed_score` for all four sides and `Completion.small` by counting actual covered cells. Each orientation has fewer than $ab$ interior tiles.
- [CellInvariance](CellInvariance.lean) combines these statements. `Completion.convolution` applies to any choice of side orders compatible with the tape data, including orders which do not extend to a solution. Its signed remainder gives the cyclic sum plus the total number of tiles of the other type. Uniqueness then follows from `table_unique` in [CellTables](CellTables.lean).

## A direct integer reader

The proof also gives an executable reader. For an input array $F$ on a cycle of length $m$, suppose

$$
 F(x)=c+\sum_{i=0}^{n-1} f((x+i)\bmod m).
$$

Let $D_k$ be the sum over $0\le i<k$ of $F(x+ni+1)-F(x+ni)$, always reducing the arguments modulo $m$. The sum telescopes to $f(x+nk)-f(x)$. By coprimality, averaging $F(x+nk)-n D_k$ over $0\le k<m$ therefore gives $n f(x)+c$. [CellInverse](CellInverse.lean) proves this formula, including exactness of the integer division. Applying it along both axes gives $mn$ times the desired count plus **the unchanged offset** from the other orientation. Because that offset lies between zero and $mn-1$, one final Euclidean division gives the count itself.

[CellTableReader](CellTableReader.lean) proves `Completion.read_slots`. [CellCached](CellCached.lean) stores intermediate arrays and proves `Completion.reconstructed_slots` for that implementation. The computation receives no interior tiles. Its guarantee is conditional on existence of a covering with the given vacancy mask and the same side data. Correct output on some proposed data alone does not establish feasibility.

## Why the side restriction matters

[CellOffset](CellOffset.lean) proves the exact behavior on windows of arbitrary width and height. If $r$ is the number of interior tiles of the other orientation, every decoded entry equals its true count plus $\lfloor r/(ab)\rfloor$. Thus two possible tables for the same side data and vacancy mask can differ only by the same integer at every slot. The counts are still exact if $r<ab$, even when a side reaches one period.

Consider a square of side $ab$ with no contacts or vacancies. One can fill it entirely with tiles of either orientation. For the orientation used, all $ab$ possible starts occur once each in the residue table by coprimality. For the other orientation the table is zero and the offset is one. Either way the reader gives a one in every entry of both tables. Here the two true tables are no longer determined by the boundary.

## How many side comparisons does one threshold use?

[CellPaired](CellPaired.lean) proves `Tiling.decoded_slot` and `Tiling.pair_slot`. In windows with no interior vacancies a count is either zero, certifying absence, or one, identifying a unique interior rectangle in every completion. [CellCounterparts](CellCounterparts.lean) matches a contact with the same ordinal in its own list after an interleaving changes. Its penetration and starting residue stay the same. Consequently the dummy keys stay the same too.

[CellLocal](CellLocal.lean) proves `threshold_local`. Fix a probe $y$ addressing a slot. If the two end exclusions at $y$ agree for two different interleavings, the statements “the tile's bottom is at or below $y$” agree. The dummy rectangles themselves can change positions. [CellChoices](CellChoices.lean) and [CellTwoKeys](CellTwoKeys.lean) show that **one comparison on each of the two sides suffices** to ensure those exclusions agree. The theorem `all_orders` chooses the two indices from a template before either filling is known. They work for every addressed slot and every pair of fillings compatible with the template. The proof uses the length-$b$ contact's number of length-$a$ predecessors, reversing the sign of the short-before-long comparison used in the Python program.

## Uniqueness of the interior

[CellOrders](CellOrders.lean) proves that two interval partitions with the same endpoints have identical starting-residue sets. In a virtual row at the bottom of an interior tile, matching dummies and end exclusions force the second filling to supply a tile with the same slot at or below this bottom. [CellUnique](CellUnique.lean) reverses the comparison, uses the distinctness of slots within each filling, and transposes the window to recover the horizontal coordinate. The result `Tiling.order_unique` is an equivalence of membership for every possible interior tile. This argument does not require the integer table reader.

## Checks

After building the Lean project, run these commands in this directory.

~~~sh
python3 -B ../audit_mixed_lean.py
python3 -B ../audit_slot_offset.py
~~~

[CellMixedExamples](CellMixedExamples.lean) prints theorem dependencies. [The audit](../audit_mixed_lean.py) compares direct tile counts, the Python cyclic inverse on the signed cells, and [the Lean reader](CellTableReplay.lean) supplied only with dimensions, tapes and the vacancy array. The replay contains 146 records and 16,508 slot entries. The 74 changed orders include 14 that fail the ordinary completion test. In all, 78 masks are nonempty. Nine slots have multiplicity greater than one, with largest value five. There are 798 negative entries in the signed cell arrays prior to projection.

The order check uses a separate exact-cover enumeration on 72 windows. Of 411 side orders, 268 have a completion. It checks 11,929 vectors of start thresholds, including 8,693 occasions where a new order has the same two comparisons as an earlier order.

The [large-window check](../audit_slot_offset.py) compares another 160 entries on seven inputs. It verifies the ambiguity on three full-period squares and the additive correction by two on four thin windows containing $2ab+1$ tiles of the opposite orientation.

The formal statements do not yet derive all the inputs of the Boolean clause compiler from the varying boundary orders in a single end-to-end proof. The full Python solver, complexity of the assembled verifier and general NP membership remain outside these results.
