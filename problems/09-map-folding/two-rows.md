# A cubic algorithm for two-row map folding

[Read the paper](two-rows.pdf) · [Try a map](https://nazeeh111.github.io/research/map-folding/) · [Lean statements](lean/TwoRows.lean) · [Reproduce the proof](joint-replay.md)

Can ten squares fit in one stack if all thirteen creases have prescribed directions? For the map below the answer is **yes**. Each cell shows its position, starting at zero at the bottom. Follow any crease to the arch joining its two numbers. On each line the arches nest or are disjoint.

[![The ENWS map with final ranks 4, 3, 5, 0, 9 above 1, 2, 6, 7, 8, with the three noncrossing pages.](two-row/figures/pages.png)](https://nazeeh111.github.io/research/map-folding/)

The decision takes **cubic time and quadratic space** on a word RAM. A separate Lean theorem puts the same language in deterministic polynomial time on a single tape. In this model, [adding a third row makes recognition NP-complete](grid-hardness.pdf). Both questions concern the existence of a final stack. A prescribed folding motion is outside their scope.

## Check one assignment

Run these commands in `problems/09-map-folding` with Python 3.10 or newer. They need only the standard library.

```sh
python3 -B two-row/checks/cubic.py 1110101111010 1000010000001
python3 -B two-row/checks/witness.py 1110101111010 --trace
```

The first command reports

```text
1110101111010 ENWS accept at (7, 5)
1000010000001 NEWS reject
```

The second gives both rows of ranks and the six steps of a sweep. Its [certificate check](two-row/checks/witness.py) reads the original bits, compares all neighboring squares and checks the arches on each page. The [interactive version](https://nazeeh111.github.io/research/map-folding/) accepts compass letters too. The [offline copy](two-row/figures/sweep.html) opens in a browser after download.

Read each row from left to right, top row first. At a square record its **east** crease and then its **south** crease, omitting absent edges. A mountain is 0 and a valley is 1. Thus $n$ columns need $3n-2$ bits. An interior vertex needs one or three mountains. The compass letter records the position of the exceptional crease. Once the first seam bit is known the letters determine the other bits. Complementing every bit reverses a valid order.

## Why one table is enough for every cut

Trace the seam out and back. Mark a convex turn by C, a reflex turn by R, and copy the north and south markers. There are two visits to each column and $2n$ letters in all. In the example the boundary reads `RCNCSRSRNR`. Read it cyclically from position 7, starting at zero.

| First corner | First side $U$ | Second corner | Other side $F$ |
| --- | --- | --- | --- |
| R at 7 | NRRCNCS | R at 5 | S |

The algorithm asks which intervals can bound a gap between two columns. Such an interval is a **cap**. On the two sides of the cut, pieces of the boundary can also meet the outside. The difference between the two sides is essential. The nonzero imbalance of the cap `CNCR` is allowed on the first side of this example.

A marker contributes $+1$ for N or $-1$ for S, with its sign flipped once for each preceding corner. A cap's balance is therefore fixed by its letters. Two prefix sums agree precisely when the intervening word has balance zero. This removes the need to try a list of possible balances for each interval.

The [six cap rules on page 4](two-rows.pdf#page=4) have at most one free split index. At a given split all required children must already be present. Any successful split suffices. For each interval in either orientation, try at most a linear number of positions. The same tables on a doubled boundary answer every cyclic cut. No layer orders are enumerated by the algorithm.

### Reading one entry by hand

For ENWS the boundary has length 10. Write it twice. Positions 10 through 13 spell `RCNC`, the reversal of `CNCR`. Only the backward reading is a cap. The [flat Lean program](lean/FlatChart.lean) puts all six answers for this interval in one number. The three low bits record whether the forward word is a cap ($A$), belongs to $U$ or belongs to $F$. The three high bits ask the same questions backwards. The value is therefore $2^3=8$.

Each row reserves 21 positions for starts 0 through 20. Only an empty interval can start at 20. Look in row 4, position 10, at address $4\cdot21+10=94$. The stored prefix values at 10 and 14 are 20 and 21. They differ, so this cap is unbalanced. The successful cut uses it on the side that allows this.

## Why the test is exact

1. **From a parse to a stack.** A column appears on both traversals. The two copies must begin and end together. Section 3 directs the gaps between columns and proves that this graph has no cycle. Sending positive flow along paths through the graph supplies consistent widths. A sweep now builds one order, reserving room for later folds whenever a counter is nonzero. Figure 3 shows why moving several columns together is safe.
2. **Choosing a stack.** An arbitrary witness can have two incompatible branches of nested steps. Section 4 minimizes the number of split pairs and then the number of strict containments. A group of visits could often move past an enclosing step. When it cannot, two visits meet in a pattern that must repeat by parity. A cut through the containment tree forces a unique occurrence, ruling out a branch. Figure 4 shows the smallest move used in the argument.
3. **From a stack to a parse.** The remaining descendants form chains. Signed counts in Section 5 identify the partner of each positive ray. Closing the path between partners forces its charge to vanish. Section 6 puts corners back between the paired letters and reads a valid cyclic cut. A shift of the cut and moves of the stack are both allowed. No algorithm has to find the minimizing stack.

### Two small traps

* The five-column map `ENWS` folds, despite the discussion on [pages 20–21 of Morgan’s thesis](https://erikdemaine.org/theses/tmorgan.pdf#page=20). [The physical ranks](lean/ENWS.lean) and [an interval derivation](lean/ENWSTrace.lean) are independent certificates.
* Deleting the middle N of `NENWS` leaves `NEWS` and changes the answer. In `NEWS` the middle column must lie inside both neighbors. Whichever of those two neighbors contains the other, a row link must cross one of the outer ray links. [ArticleExamples](lean/ArticleExamples.lean) proves this obstruction on the pages and supplies an explicit parse of the longer word.

## Theorems and implementation

Start with [TwoRows.lean](lean/TwoRows.lean). For every binary word, `TwoRows.finite_decision` says that the executable returns true exactly when some positive width fits the word and the cells can be assigned all ranks from zero to the area minus one. The decoder, one-tape machine and finite stack statements are linked by proofs.

| Question | Where to look |
| --- | --- |
| Which ranks and edges are allowed? | [Sheet, edge and validity](lean/RowExtension.lean), [raw decoder](lean/HeightLanguage.lean), [consecutive ranks](lean/ConsecutiveRanks.lean) |
| Why can we forget the counter index? | [Cap balance](lean/CapBalance.lean), [Boolean grammar](lean/BooleanCaps.lean), [prefix sums](lean/BalanceTape.lean) |
| Why do the two auxiliary corners disappear? | [The printed cyclic test](lean/PaperCriterion.lean) |
| Where is the algorithm? | [Bounded rules](lean/CapCell.lean), [their converse](lean/CapFill.lean), [exterior pieces](lean/EndCell.lean), [array construction](lean/ChartRows.lean), [executable decision](lean/CyclicChart.lean) |
| Where do the two directions meet? | [Soundness](lean/WordSound.lean), [fork elimination](lean/ClearOrder.lean), [partners](lean/ChainPairs.lean), [cut construction](lean/CleanCuts.lean), [completeness](lean/ClassificationTwo.lean) |
| How much fits at one address? | [Six-bit chart and biased sums](lean/FlatChart.lean) |
| What is the time bound? | [Exact loop charge](lean/ExactVisits.lean), [machine clock](lean/BoundaryTarget.lean), [both heights](lean/TwoRows.lean) |

The formal arguments and the paper use different presentations in places. For example, the paper counts labelled events on trees and a multigraph. Lean uses finite parity identities on sets of gates. Both routes establish that a suitable witness has no fork.

## Earlier work and credit

The polynomial result predates this work. [MIT’s project list](https://courses.csail.mit.edu/6.849/fall10/project.html) records Eric Liu and Tom Morgan’s project. [MIT’s lecture notes, page 9](https://courses.csail.mit.edu/6.849/fall20/lectures/L01.pdf#page=9) credit Erik D. Demaine, Eric Liu and Tom Morgan. [Morgan’s thesis](https://erikdemaine.org/theses/tmorgan.pdf#page=31) presents the $O(n^9)$ algorithm and credits David Charlton and Yoyo Zhou for the ray diagram idea.

Demaine’s repair supplies the idea of reserving space, the two successive minimizations and the parity of visits. He also suggested checking two rows formally alongside the three-row theorem. The present work completes the [earlier interval method](https://github.com/nazeeh111/open-mathematics/blob/89cedcaa7db3d226a13aa961950437c2499d49ae/problems/09-map-folding/two-rows.pdf) with a direct proof from stacks to interval parses and a cubic implementation. The paper is self-contained. It uses no unpublished source files.

In the strip search, a valid join and all its other required ports must succeed together. The disjunction in [equation (4.1)](https://erikdemaine.org/theses/tmorgan.pdf#page=34) can bypass the join. The [Appendix A scan](https://erikdemaine.org/theses/tmorgan.pdf#page=55) must advance after a match and check the final upper marker. The interval proof gives an independent route from the fully labelled input to the answer. It does not identify table entries with strip states or certify the literal thesis pseudocode.

Nazeeh Abdul-Hadi directed the investigation, specified the shared input and machine model, requested independent challenges and brought the earlier interval work together with Demaine’s repair. OpenAI Codex developed the arguments, formalization, software and exposition under that direction. Separate Codex reviews tested the mathematics, code and statement. This is a research preprint. The [verification record](joint-replay.md) distinguishes proof, computation and review.
