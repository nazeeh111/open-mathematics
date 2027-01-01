# Lean verification

## What the five-input theorems say

* [MarkedComplete](MarkedComplete.lean) proves `PalletLoading.Marked.Serial.bit_iff` for the original real placement problem. [The executable reader](marked-complete.md) uses [automatic reconstruction](marked-auto.md) and a finite search for the remaining tiling.
* [LeastLift](LeastLift.lean) proves `PalletLoading.Least.real_minimum`. [LeastTransfer](LeastTransfer.lean) proves `PalletLoading.Least.marked_iff` after changing the dimensions. [LeastWheel](LeastWheel.lean) gives a uniform bound for the square family. [Read the hypotheses and precise scope](../least-lean.md).
* The reference reader may take exponential time. The [quasilinear word length and efficient verifier](../quasilinear.pdf), the five-floor formula and the sampled rank lower bound are proved on paper. These are separate from the Lean length bound and completion search.

[Mixed cells](mixed-lean.md) and [fixed cells](cell-lean.md) document supplementary readers. The formal results do not establish general membership in NP.

## Build

Run these commands in this directory with Lean 4.19.0 and Lake. The compiled
cache is optional and avoids building the Mathlib imports locally.

```sh
lake exe cache get Mathlib.Algebra.BigOperators.Fin Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Group.Basic Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.Order.Floor.Ring Mathlib.Data.Finset.Prod Mathlib.Data.Finset.Lattice.Fold Mathlib.Data.Fintype.BigOperators Mathlib.Data.Fintype.EquivFin Mathlib.Data.Fintype.Prod Mathlib.Data.Fintype.Sum Mathlib.Data.Fintype.Sigma Mathlib.Algebra.BigOperators.Group.Finset.Sigma Mathlib.Order.WellQuasiOrder Mathlib.Data.Int.Basic Mathlib.Data.Int.GCD Mathlib.Data.Int.ModEq Mathlib.Data.List.Basic Mathlib.Data.Nat.Find Mathlib.Data.Nat.GCD.Basic Mathlib.Data.Nat.ModEq Mathlib.Data.Real.Archimedean Mathlib.Data.ZMod.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.LinearCombination Mathlib.Tactic.NormNum Mathlib.Tactic.Ring
lake build
```

On macOS versions where the bundled linker produces a cache executable that
fails to launch with a `__DATA_CONST` error, run the cache tool through Lean:

```sh
lake build +Cache.Main
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get Mathlib.Algebra.BigOperators.Fin Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Group.Basic Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.Order.Floor.Ring Mathlib.Data.Finset.Prod Mathlib.Data.Finset.Lattice.Fold Mathlib.Data.Fintype.BigOperators Mathlib.Data.Fintype.EquivFin Mathlib.Data.Fintype.Prod Mathlib.Data.Fintype.Sum Mathlib.Data.Fintype.Sigma Mathlib.Algebra.BigOperators.Group.Finset.Sigma Mathlib.Order.WellQuasiOrder Mathlib.Data.Int.Basic Mathlib.Data.Int.GCD Mathlib.Data.Int.ModEq Mathlib.Data.List.Basic Mathlib.Data.Nat.Find Mathlib.Data.Nat.GCD.Basic Mathlib.Data.Nat.ModEq Mathlib.Data.Real.Archimedean Mathlib.Data.ZMod.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.LinearCombination Mathlib.Tactic.NormNum Mathlib.Tactic.Ring
lake build
```

The concrete theorem `PalletLoading.real_packing_iff_integer` specializes
`PalletLoading.packing_iff_integer` to Mathlib's real numbers. It takes a
finite indexed family of rectangles with integer side lengths and an
orientation fixed for each item. Coordinatewise floor preserves the item
count and orientations, lower and upper pallet bounds, and whichever of
the four weak separation inequalities holds for each distinct pair.
The reverse implication embeds the integer coordinates into the reals.
Since the theorem applies to any choice of widths and heights, it also
applies when orientations may be chosen freely.

The predicate expresses disjoint interiors by the four axis-separation
inequalities. For positive side lengths, `PalletLoading.Hole.geometric` in
[HoleInterface](HoleInterface.lean) proves that these separations are
equivalent to disjoint open interiors.

The thin-pallet lemma `PalletLoading.integer_horizontal_separation` proves
that two items whose heights sum to more than the pallet height must be
horizontally separated in any integer packing. For opposite orientations
of an `a` by `b` box, the sum of heights is `a + b`. This lemma concerns
separation of a pair. The thin-pallet algorithm and its complete
correctness proof are outside the Lean development.

`PalletLoading.real_profile_gap_no_nine` combines the real-coordinate equivalence
with the integer obstruction in `ProfileGap.lean`. Each 2 by 5 item occupies
two cells in the class `(x + y) % 5 = 4`. The 13 by 7 pallet has only 17 such
cells, and disjoint items cannot share one. Nine items would require 18.

`PalletLoading.profile_gap_eight_fits` checks a placement with six upright
items along the bottom and two rotated items along the top. The same
coordinates give a real packing.

The generic equivalence and thin-pallet lemma can also be checked
independently using `lean PalletLoading.lean` with the bundled `Std`
library.

## From real packings to marked lines

[The marked-column proofs](marked-sweep.md) start from an arbitrary real packing with coprime tile sides and recover the profiles for every choice of marked columns on one integral representative. This uses the original disjoint-interior predicate. A separate [soundness theorem](MarkedFinish.lean) transfers a physically checked completion on the geometric kernel back to the original five inputs.

[The 31-tile example](MarkedThirtyOne.lean) verifies the actual 132 data bits plus padding. [The bit reader](marked-bits.md) parses all 17 bytes and rejects an altered padding bit. The two columns and the short row recover twelve tiles. Lean checks nineteen more explicitly and proves that $n$ copies of a $2\times3$ tile fit in $17\times11$ exactly when $n\le31$.

[Four-sided windows](cell-lean.md) formalizes the binary tests, the local coverage calculation and the virtual rows used in the [paper](../four-sides.pdf). The [checks on the geometric examples](../audit_cell_lean.py) and the [virtual row tests](../audit_virtual_lean.py) compare Lean with Python. The formalization does not yet connect every comparison across varying orders to the entire global verifier.

[ClockBarrier](ClockBarrier.lean) proves a necessary delay across a rectangle of comparisons given the local movement data for [two openings](../single-spare.md). [ClockBarrierCheck](ClockBarrierCheck.lean) checks the statements and dependencies. Run `python3 -B ../audit_clock_barrier.py` to replay movement records. Extracting these records from arbitrary strips and proving sufficiency are parts of the mathematical proof.

## Orders and vertical cuts

[What a vertical cut tells us about pallet loading](../phase-strands.pdf) uses two separate reductions. One limits how often the starting residue of a tile changes along a vertical section. The other replaces a graph with one layer per column by calculations at the ends of a strip. The formal proofs concern these steps.

### How many runs can a cut have?

In a height-$H$ column, read the tiles from bottom to top and separate the two orientations. A letter in each list is the left edge modulo the tile width. A *run* consists of consecutive copies of the same letter. For tile lengths $a,b$ put $q=\lfloor H/(ab)\rfloor$.

| Lean file | What is proved in `PalletLoading.Phase` |
|---|---|
| [PhaseNormal](PhaseNormal.lean) | `Edits.normal` replaces any sequence of substitutions starting from the empty word by insertions at no greater cost. Replacing a repeated letter costs one if its count changes modulo the width, zero otherwise. `Edits.reverse` reverses a path with the same cost. |
| [PhaseRuns](PhaseRuns.lean) | `phase_runs` bounds the runs in a length-$m$ word reached from a constant word at cost $k$ by $2(k+\lfloor m/b\rfloor+1)-1$ for modulus $b$. `sharpened` and `both_walls` use information at one or both ends. |
| [PhaseSweep](PhaseSweep.lean) | `Cut.edits` and `Sweep.edits` charge substitutions to adjacent vacant cells. `prefix_bound` gives $2q+8D+2$ runs in the two lists together for a prefix with $D$ vacancies. For a complete sweep with $K$ vacancies, `interior_bound` gives $2q+4K+2$ at each column. |
| [PhasePartial](PhasePartial.lean) | `partial_bound` gives $2q+8K+8$ runs for the mixed list obtained while filling the next column. It assumes the local expenditure bounds and a height of at most $H+\max(a,b)$, allowing one tile to extend past the current level. |
| [PhaseRunExamples](PhaseRunExamples.lean) | The five-by-five example checks all four cuts, the two half sweeps and a partial column. The insertion example attains five runs. |

The cut data give the persisting letters, the counts and vacancy totals in each gap, and equality of heights on both faces. The prefix estimate applies even to a search branch that cannot be completed. The tighter estimate for a complete sweep uses both outer walls.

### How can one skip the middle of a strip?

Between events the two lists of groups stay fixed. Boolean comparisons specify whether a group from one list lies below one from the other. A comparison can change only at a cut where both groups can renew. Implications between comparisons enforce the order within each list.

| Lean file | What is proved in `PalletLoading.Strands` |
|---|---|
| [StrandCuts](StrandCuts.lean) | `crt_iff` identifies the simultaneous residues given coprimality and an inverse. `stretch_boundary` and `stretch_open` locate the first eligible cut in an interval. The forward, backward and vacancy formulas handle physical coordinates. |
| [StrandSweep](StrandSweep.lean) | `sweep_iff` identifies the computed prefixes with reachability in the full finite graph. |
| [StrandEndpoints](StrandEndpoints.lean) | `two_iff` combines both directions. `before_valid` and `before_ends` fill the interior without changing the endpoints. `before_unique` and `before_eligible` limit each comparison to one legal change. |
| [StrandIncrement](StrandIncrement.lean) | `Trace.cert` and `Cert.reachable` give exact reachability for the union of the two tables after a sequence of passes. `Trace.feasible` gives the consistency test. |
| [StrandNetwork](StrandNetwork.lean) | `localArc_iff` and `complete_endpoint` connect the local passes to paths through supplied implications between strips. `network_iff` proves equivalence with feasibility and `complete_unique` gives the change bound. |

Reachability and assignment play different roles. An endpoint can receive a forced truth from the other end. The final assignment can additionally set an interior comparison to true when it is true at both ends. That is what permits the one-change bound.

[StrandExamples](StrandExamples.lean) reports the theorem dependencies. The reported axioms are confined to `propext`, `Classical.choice` and `Quot.sound`. After the build above, run these commands in this directory.

~~~sh
python3 -B ../audit_phase_runs.py
python3 -B ../audit_strand_lean.py
~~~

The [word audit](../audit_phase_runs.py) compares 4,372 costs and checks physical cuts. The [comparison audit](../audit_strand_lean.py) calls [StrandReplay](StrandReplay.lean) and checks 6,236 rows against Python, including 128 networks of which 99 have conflicts. These are finite checks. The formal statements begin with local cut data or a comparison graph. Extraction of those data from arbitrary packings, the short arithmetic records, the uniform tiler, the Python programs and the new complexity bounds remain outside these Lean proofs.

## Recovering omitted boxes

[Paper](../forced-crossings.pdf) · [Word and replay](../replay-crossings.md#check-the-implementations)

The physical proof below starts with panel data. The following Lean modules prove statements about the earlier reconstruction steps.

- [ForcedCrossing](ForcedCrossing.lean) proves that a missed intersection would create a corner product of $-1$, including at a run endpoint. The theorem `screen_decoder` in `PalletLoading.ForcedCrossing` characterizes a unique common hidden target. It assumes valid ordered scans, matching ownership in the common region, a common choice of retained boxes, blocked shared triples and the local four-way sign rule.
- [VisibleCuts](VisibleCuts.lean) and [RunRanks](RunRanks.lean) connect clipped end slots, monotonicity and facing sides to this test. [GraphRank](GraphRank.lean) uses coverage of the actual internal slots by the opposite family and disjoint neighbor intervals. [IndexedDecoder](IndexedDecoder.lean) proves the count, zero-based rank and offset formulas from the resulting graph. [Examples](CrossingExamples.lean) include switches at endpoints.
- [ClippedOrder](ClippedOrder.lean) proves that recording gaps only up to $d+1$ preserves all comparisons and ties after shifts of at most $d$ steps. Its fixed-length formula determines the carry by comparing residues.
- [DigitCarry](DigitCarry.lean) handles the signed integer equations. For $m$ rows of absolute sums at most $R$, at most $(2R+3)^m$ states occur at a layer. With $n$ variables there are $2^n$ simultaneous choices. The test for ending at zero requires right-hand sides that fit the digit budget. The more general `solve_iff` compares the terminal state to the remaining signed quotient. [Small tests](CarryExamples.lean) exercise both versions.

After `lake build`, the commands below run the comparisons from the parent directory. [CrossingReplay](CrossingReplay.lean) reads the two bounding boxes of each run. It does not receive the omitted targets. The Python program supplies the run grouping and checks Lean's answers against the original layouts.

~~~sh
(cd .. && python3 -B audit_carry_lean.py)
(cd .. && python3 -B audit_crossing_lean.py)
~~~

The 64 arithmetic comparisons included 521-bit budgets. The geometric replay checked 2,362 candidate pairs, 43 clipped endpoints and 1,030 recovered records across 32 layouts. The quantified proofs do not extract the scan hypotheses from arbitrary physical packings, prove the full geometric transfer, parse the binary file or establish the integer-hull bound, execution time or overall certificate size. These steps have separate mathematical arguments. The seven new proof modules and one additional example report used only standard axioms.

## Packets and their unions

[Compare the Lean and Python readers](../replay-sweeps.md#replay-the-lean-readers) · [Geometric proof](../diagonal-packets.pdf)

The distinction between a certificate and a bound on its size matters here. [PacketUnion.lean](PacketUnion.lean) accepts a list of rectangular envelopes. Each holds one ordinary grid or a diagonal array of grids. Checking a list of $P$ panels takes one local test per panel, $P(P-1)/2$ separation tests and a sum of counts. The number of tiles inside a panel need never be enumerated. These operation counts describe the code. The module does not formalize a bit-cost model.

* [DiagonalPacket.lean](DiagonalPacket.lean) proves separation, coverage outside the stated vacancies, and the sharp count in a single envelope for both signs of the unit change. [DiagonalReplay.lean](DiagonalReplay.lean) supplies executable comparisons.
* In `PalletLoading.PacketUnion`, `verify_iff` characterizes the Boolean test by the explicit panel laws. `checked_index` and `verify_sound` give a packing of the requested size in the original units. This includes common factors, wall remainders, transposition and both tile orientations. The exact threshold results `five_exact` and `mixed_exact` cover 300 tiles on $136\times139$ and 2,120 on $681\times688$.
* `original_iff` says that some accepted panel list exists exactly when the original real-coordinate packing exists. Its converse can use one panel per tile. This proves no uniform polynomial bound on list length.
* [CorridorForest.lean](CorridorForest.lean) proves `PalletLoading.CorridorForest.exists_short` for a nonempty family of assignments supplied with ordered lists and the stated transfer property. With $F$ barriers and $k=3F+1$ it bounds the number of positive weights by $6k+(9k)^2$. [CorridorProducts.lean](CorridorProducts.lean) checks the local arithmetic for merging cuts and deleting a target. The extraction of the lists from geometry, the full transfer, and the deduction of compactness for the promised family are in the paper.

The word parser, conversion to physical envelopes, product inequalities, and the sweep and inverse theorems are outside these formal proofs. The four proof modules have 69 selected axiom reports in total. They use only subsets of `propext`, `Classical.choice` and `Quot.sound`.

## Compressed layouts and vacancy counts

`DefectConstruction.separatedVacancyFamily` in the `PalletLoading` namespace
builds a layout derivation for each exponent, with unit vacancies, homogeneous
grids, cuts and a five-part partition. Lean checks the pointwise partition of
a grid cell, area accounting, the size recurrences and the four divisible
differences used to obtain the residues.

`PalletLoading.residueWasteFromCoordinates` starts from a finite list of
integral rectangles satisfying coordinate containment, one of the four pairwise
separations, and a side equal to the modulus. It derives the residue table of
the actual uncovered cells as a product minus additive terms.
`PalletLoading.residueWasteOneByK` proves the table constraint for the specified
high-class sizes, and `residueVacancyAxisSeparation` proves the modular distance
inequality.

The derivation type and the cell-list representation are separate from the
earlier `Fits` predicate. Their end-to-end integration, identification of the
concrete high classes, the real-coordinate block-list lower bound, the signed
cover counterexample, count normalization, and the complexity conclusions
are proved or checked outside Lean.

## Width reduction and fractional packing

`PalletLoading.phaseWordsOfEqualHeightGap` checks the local word-equivalence
step for a full-column cut. The equivalence permits insertion and deletion of
homogeneous phase blocks. The normal-form, connection and width-period
theorems are written proofs.

`PalletLoading.FractionalPeriod` verifies the seed placements, their total
quarter-weight and the capacity bound on all 704 cells, with kernel reduction.
It proves the row-profile arithmetic and final mod-four obstruction for the
integer case. It also proves induction over a phase-dependent transition if
two checkpoint states agree. The equality of the actual finite frontier sets
is checked by Python. The LP's fractional row-flow decomposition, its
aggregate residue arguments and the unrestricted complexity question are
outside these Lean theorems.

`PositiveBoundary.lean` proves exact counts for positive commutator factors
in arbitrary groups, the complementary count for two finite-order generators
and padding by blocks giving the identity. The Chinese remainder decomposition,
winding-number necessity, topology of the stable surface, and comparison
with geometric feasibility are outside these Lean statements.

## Scaling and the cyclic criterion

[`Normalize.lean`](Normalize.lean) proves `PalletLoading.normalize_factor` for any positive common divisor. Its specialization `normalize_gcd` connects the original real-coordinate instance to the integral board with both pallet dimensions rounded down after division. It uses integer division on the individual coordinates and multiplication for the reverse implication.

The public statement `PalletLoading.Acceptance.original_array` uses the original $A,B,a,b,n$ on the packing side. The arithmetic promise and the eight natural-number layout parameters use the scaled dimensions. The normalized tile sides are distinct, $n>0$, each board length has **at most** one nonnegative filling sum, and $0<K<\min(a',b')$ for the normalized waste. Existence of a filling sum follows from a packing. The theorem proves both implications with an independent orientation choice per tile. [`Acceptance.lean`](Acceptance.lean) also spells out the normalized theorem with all real-coordinate inequalities visible.

The stronger original-input statement [`PalletLoading.Acceptance.original_tight`](TightArray.lean) also accepts equality in the bar bound. Keep the positive waste, distinct reduced sides and at most one filling sum per length. For **each** reduced side $m$ separately it suffices that $K<m$ or $K=D_m$. For board dimensions $W,H$ after scaling, $D_m=\min(rs,(m-r)(m-s))$ where $r=W\bmod m$ and $s=H\bmod m$. The theorem includes ties. It establishes existence of a layout and the converse, allowing arbitrary real coordinates in the input predicate.

The main dependencies are grouped by what they prove.

- [`CyclicGeometry`](CyclicGeometry.lean) and [`CyclicPacking`](CyclicPacking.lean) give arbitrary-pair separation, wall bounds, the disjoint family of tiles and its count.
- [`EmptyLines`](EmptyLines.lean) and [`LineBalance`](LineBalance.lean) count the missing cells and the orientation totals on vacancy-free residue classes.
- [`BarBound`](BarBound.lean) proves the lower bound from the real predicate. A signed count forces the vacancy projection to contain one whole product of classes. At positive equality this gives a vacancy-free class on each axis. [`TightArray`](TightArray.lean) converts these into the arithmetic and geometric equivalence.
- [`ArrayArithmetic`](ArrayArithmetic.lean) and [`BuildArray`](BuildArray.lean) obtain the signs, factorizations and layout divisibilities.
- [`CyclicCriterion`](CyclicCriterion.lean) and [`SmallWaste`](SmallWaste.lean) assemble necessity and sufficiency, including board lengths with no filling sum.

A second result gives the exact full-grid threshold directly in the original units. Let $0<a<b$, $w=\lfloor W/a\rfloor$ and $h=\lfloor H/a\rfloor$. [`ShortGrid.lean`](ShortGrid.lean) proves $n\le wh$ by sampling unit lines and counts the orientations when equality holds. [`Balanced.lean`](Balanced.lean) proves the converse construction, sharing the separation lemma for complementary prefixes with the cyclic proof. [`FullGrid.lean`](FullGrid.lean) combines the arguments into `PalletLoading.Acceptance.full_short_grid` for $w>0$, and `no_higher_count` excludes any larger count. These are propositions about arbitrary real placements. The one-below theorem is outside this formalization.

## Comparing wall profiles

[`AxisChange.lean`](AxisChange.lean) fixes one orientation for each tile and compares the sets of feasible sums on each axis. The implication `change` permits unrelated target lengths on the two axes. `original` establishes the relation to real placements and `equivalent` proves invariance of the original decision predicate under equality of both wall profiles. `profiles` reduces the inclusion condition to a quotient bound and a comparison of capacities at each admissible multiplicity.

`mixed_levels` proves a two-way vertical change used in Section 25. For $b=Da+r$, $0<2r<a$, and $Na<3b$, the two tile heights $a,b$ may be changed to $2,2D+1$ and the wall $b+Na$ to $2D+1+2N$. Widths and the chosen orientations stay fixed. The proof bounds the number of long tiles on a vertical chain by three and compares every case. The cardinality calculations and the special layouts in the paper remain written arguments.

## A fixed normalized short side

[FixedSide.lean](FixedSide.lean) proves `PalletLoading.Grids.original_fixed`. The order of quantifiers matters. For each positive $a$ there exists $M$ such that for **all** $A,B,u,v,n$ with $u,v>0$, $g=\gcd(u,v)$ and $\min(u/g,v/g)=a$, the following are equivalent.

1. The original board has a real packing of $n$ tiles with the two orientations allowed independently.
2. On the board with the two quotients rounded down there are at most $M$ separated integral boxes. In each box the lengths are multiples of the oriented tile sides $a,b$, where $b=\max(u/g,v/g)$. The sum of their areas is at least $nab$.

[GridCertificate](GridCertificate.lean) defines the boxes and proves soundness by subdividing each grid and injecting the required finite set of tiles into the resulting positions. Empty grids can be deleted. [GridBoundary](GridBoundary.lean) handles compaction and a single possible orientation. [GridApprox](GridApprox.lean) gives a packing with at most eight grids and waste at most the long-side bar product plus $8a^2 b$. [ResidueTable](ResidueTable.lean) decomposes the missing cells and evaluates a weighted sum. [StretchWeights](StretchWeights.lean) and [GridStretch](GridStretch.lean) select unit lengths and check separation and area under the two coordinate changes. [GridLift](GridLift.lean) restores full strips using at most four more grids.

The final argument assumes failures at arbitrarily large grid caps. A well-quasi-order gives a nondecreasing subsequence of the tagged boards. The first layout in that subsequence supplies a certificate for a later one at a cost of at most one grid per original tile plus four, a contradiction. This proves a grid bound with no unproved problem-specific hypothesis. The proof does not evaluate the bound, implement the finite list or formalize the bit complexity, period corollary or template theorem of the [fixed-side paper](../fixed-side.pdf).

## Short side three

In [the paper](../short-three.pdf), the normalization is performed before the bounds below. All packing statements in this group apply to arbitrary real placements of axis-parallel tiles with independent quarter turns.

- [Samples](Samples.lean) proves the sampled-line intersection count and the inequalities for linear upper bounds on a line's capacity. [ThreeProjection](ThreeProjection.lean) applies these to the quotient pairs $(4,4),(5,4),(3,3)$. [ThreeColumns](ThreeColumns.lean) proves the two additional impossibility results by counting columns modulo three, including the edge restriction for a single vacant cell in a row. Together these are the geometric exclusions in Lemma 3.1. [ThreeExcluded](ThreeExcluded.lean) substitutes the three explicit waste formulas into the projection bounds. Identifying the relevant candidate by division and taking residues is done in the paper.
- [ThreeSquares](ThreeSquares.lean) proves the exact optima on squares of side $5b-3$. The theorems `one_exact` and `two_exact` handle $b=3d+10$ and $b=3d+11$, $d\ge0$, with optima $25d+72$ and $25d+80$. The theorem `square_62` states $\mathrm{RealPacks}(62,62,3,13,n)\iff n\le97$.
- [FrameRegions](FrameRegions.lean) composes rectangular regions with bounds on waste. [FrameTable](FrameTable.lean) uses kernel reduction with `decide` for 324 residue and sign choices. The digits encode witnesses for two cuts, checked for the required arm conditions and sum of losses. [FrameArm](FrameArm.lean) proves the arm constructions, including an explicit seven-grid layout. [FrameLarge](FrameLarge.lean) proves `PalletLoading.Regions.large_exact`. For $b>3$, $3\nmid b$, $W,H\ge5b$, one has
  $\mathrm{RealPacks}(W,H,3,b,n) \iff n(3b)+\min(rt,(b-r)(b-t))\le WH,$
  where $r=W\bmod b$ and $t=H\bmod b$.
- Other constructions below the threshold, the hull evaluation, the full algorithm and its bit complexity have written proofs. The formalizations do not verify the Python implementation.

## Variable long side

The [effective bounds paper](../bar-equality.pdf) uses a simultaneous change of both wall dimensions. The real packing predicate permits a separate orientation for every tile, arbitrary real lower coordinates and contact along boundaries.

- [SignedGeometry](SignedGeometry.lean) proves the signed indicator identity by telescoping over cells. [SignedBoxes](SignedBoxes.lean) uses this identity for containment and separation, discards zero-area images and splits the aligned boxes into tiles. The coordinate maps need only have the right signs on whole tiles and unit vacancies.
- [SignedPeriod](SignedPeriod.lean) gives the maps on a pair of full residue samples. [SignedEquality](SignedEquality.lean) derives these samples from a strict minimum of the two products and equality of the waste. [BarProgression](BarProgression.lean) proves the equivalence with both dimensions and the second tile side changed, including the count shift $kQS$. The theorem `PalletLoading.Signed.repeat_original` allows a common positive divisor of the original tile sides and floors the scaled walls. The reduced period can be shorter than the other tile side.
- [LowVacancy](LowVacancy.lean) proves `PalletLoading.Bands.two_periods` from any real packing under the unique filling sum, height quotient and strict negative product hypotheses. The conclusion is $\beta(W\bmod a)\le 2(b-W\bmod b)$. [NineGrids](NineGrids.lean) proves `nine_exact` for specified layer heights $u,v$ and cut $L$ satisfying its arithmetic hypotheses. Identifying these values with a modular inverse in the general statement is in the written proof.
- [BandAcceptance](BandAcceptance.lean) specializes these results. For $k,p\ge0$ the optimum on the $(7+8k)$-square with tiles $4\times(3+4k)$ is $4+4k$. On $(4108p+5134)\times4617$ with tiles $4\times1027$ it is $4617p+5769$. A third theorem uses sides $44,11297$ and walls $11(4108p+5134)+3,11\cdot4617+7$.
- The finite strip search, the exchange sequences and their scheduling, the two full parameterized algorithms, bit costs and implementation are outside Lean.

## Long strips

[The paper](../long-strips.tex) writes $p=ab$ and $g=(a-1)(b-1)$. Here $a<b$ are coprime reduced sides. The following are the kernel-checked results.

- [BandFronts](BandFronts.lean) proves composition and geometric soundness between two lists of starting abscissas. [BandMotion](BandMotion.lean) and [BandGap](BandGap.lean) move adjacent groups and realize a gap in width $7p$. [BandShelves](BandShelves.lean) checks the split of Section 3 in the remaining case.
- [JointProfiles](JointProfiles.lean) combines the two orientations. [ColumnTracks](ColumnTracks.lean) proves that the two lists admit a common subdivision, bounds its length, constructs the full packing and proves the decision in Theorem 3.1. `PalletLoading.Fronts.original` accepts the original lengths, either order of each pair, and any requested count. With gcd division and flooring, sorted $W\ge H$, $H\ge p+2g$ and $W\ge30ap$, it proves equivalence of `RealPacks` to the two modular lower bounds on waste.
- [PhaseCounts](PhaseCounts.lean) proves the column height equation and the prefix formula for each residue at each cut. [MiddleSites](MiddleSites.lean) obtains the three prescribed columns from the two strict bar bounds. [MiddleDrop](MiddleDrop.lean) proves the middle-vacancy contradiction. [TwelveGrids](TwelveGrids.lean) proves packing by the explicit twelve rectangles.
- [SharpFamilies](SharpFamilies.lean) extends the packing by complete strips and proves both exact families of Proposition 3.4. `PalletLoading.Phases.original_sharp` includes gcd division, flooring and sorted dimensions. Its conclusion is $n(ab)+(ab+3)\le WH$ if and only if the requested real packing exists, with the family and its parameters as arithmetic hypotheses. The positive and negative counts at width 49,512 and height 124 are instantiated.

The extra height range in Section 5, the general parallel construction of Section 4, the bit complexity, access by index, and correspondence to the Python implementation are outside this formal coverage. Section 3 already covers the sharp height for $b=a+1$. See the [numerical and independent checks](../verification.md#sharp-height-threshold).

## Below four long sides

[SamplePeaks.lean](SamplePeaks.lean) proves `PalletLoading.Peaks.both`. A real packing with independent orientations gives a single split into the two tile counts and maxima of the sampled line counts at both moduli. The inequalities of Theorem 3.1 in the [paper](../four-heights.pdf) hold for every valid nonnegative integral line support. The proof counts incidences, including a tile repeated across columns of the same residue, and couples the two maxima using the intersection cells. The maxima over absent sample classes can be taken as zero.

[TwoBandExample.lean](TwoBandExample.lean) proves `PalletLoading.Peaks.forty_five` for all nonnegative period counts and requested counts. On a board of width $105+84j$ and height 45 with tiles of size $7\times12$, the real packing predicate is equivalent to $n\le55+45j$. The upper proof uses three supporting inequalities. The lower proof uses four initial boxes and an extension by two grids. `PalletLoading.Peaks.original` also covers division by any common scale and the flooring of the two wall lengths.

Both files compile with warnings treated as errors. Their axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. The two-band timetable and count formula, the hull and integer programming algorithms, implementation checks and running times are outside these Lean results.

## Mixed vacancies

The [paper](../mixed-vacancies.pdf) uses normalized tile sides $2\le a<b$ and the modular inverse $h$ given by $hb=da+1$. The layer constructions put the wall $(Ka+t)b$ first. The paper's positive integer $J$ is written as $J+1$ when Lean needs a positive width period count. The files use Lean 4.19.0.

* [GridLayers](GridLayers.lean), [GridRows](GridRows.lean) and [GridSegment](GridSegment.lean) extend the earlier geometric argument to stacks and nonuniform rows. The signed inequalities in [StackTables](StackTables.lean) suffice to build a real packing after clipping counts to their intervals. [StackSupply](StackSupply.lean) checks the numerical conditions and the split of the terminal counts.
* [StackRounding](StackRounding.lean) proves the construction in Section 7. [StackMeeting](StackMeeting.lean) locates the possible correction and proves both ordering conditions in Section 6. [StackSmall](StackSmall.lean) supplies the integer tables for that case. [StackConclusion](StackConclusion.lean) includes the zero case. `Instance.original_tests` proves the lower bound one below area and the sufficient test in Theorem 1.3 for $h\ge2$, after division by a common tile factor and flooring of both walls. `Instance.necessary` proves the color test when $hx+t\le a$.
* [StackedGrids](StackedGrids.lean) proves the construction with returns for $K\ge2$. `with_returns` in StackConclusion includes $K=1$. [BackwardSteps](BackwardSteps.lean) gives sufficient arithmetic conditions for the second construction in Section 10. It checks the stride, changing heights, remaining strips and total loss. Its hypotheses allow any suitable common divisor. The canonical choice and its dominance are justified in the paper.
* [MixedVisits](MixedVisits.lean) proves the arithmetic in the repeated-visit argument. `interior` and `forbidden` locate an interior cut and rule out equality with a clean prefix. `bracket` proves the increase forced by successive bracketing cuts. `repeats` bounds the number of repeated indices by their separation. `charge` sums the resulting bounds over ordered joins on one sample. These lemmas have explicit hypotheses on counts, indices and order. The construction of those data from an arbitrary real packing and the full obstruction of Theorem 1.1 remain written proofs.
* [StackExamples](StackExamples.lean) checks the 1,478-tile construction and exact optima of 733, 2,353, 2,598, 8,295, 42,758 and 145,679. It also checks nonzero remainders after scaling, and Example 11.1 with $z=2^{51}+1$ in the return construction.

The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The membership tests, verification algorithms and bit complexity proofs in the paper are separate from the formal geometry. The formalization does not execute or verify the Python or browser programs. After the default build, check the independent import with

```sh
lake env lean -j1 -DwarningAsError=true StackExamples.lean
```

## Staggered grids

In the notation of [the paper](../staggered-grids.pdf), $W=(Ja+s)b$ and $H=(Ka+t)b$, where $st=ma+q$ and $b=da+1$. The construction exchanges the axes. The Lean arguments therefore put $H$ first, and write $J=h+1$.

* [ColumnFront](ColumnFront.lean) checks the invariant below a function of the horizontal coordinate. Each added rectangle has a grid certificate. A flat interval may instead advance by one and charge the resulting vacancies.
* [GridLayers](GridLayers.lean) proves the two ordinary operations on staircase boundaries. [GridRows](GridRows.lean) proves the row inequalities and counts the loss. [GridSweep](GridSweep.lean) assembles the rows and fills the top strip.
* [GridFloors](GridFloors.lean) checks the rounding in both directions. [StaggeredGrids](StaggeredGrids.lean) proves exactness without returns for $0<q<a$ and $q\le m\le q\min(d,K)$ under the wall and residue hypotheses.
* [GridReturn](GridReturn.lean) fills the middle columns and outside strips of a return. [GridSegment](GridSegment.lean), [GridBatches](GridBatches.lean), [GridTail](GridTail.lean) and [GridFinish](GridFinish.lean) establish the induction on the number of returns, the last segment and the arithmetic at two width periods.
* [FoldedGrids](FoldedGrids.lean) proves the complete sufficient construction on (3), with both period counts variable. The theorem `original_folded` states both directions for the original real placement under scaling by a common divisor with possible remainders on the walls.
* [PeriodProfiles](PeriodProfiles.lean) checks the endpoint inequalities of Proposition 9.1 and uses [AxisChange](AxisChange.lean) to prove that the original decision is preserved for every requested count. [StaggeredChecks](StaggeredChecks.lean) independently imports the results. It checks both 4,091 and 4,092, a scaled case, two length changes preserving the 970-tile maximum, and a family member with $J=K=q=2^{100}+1$.

All the statements refer to the original orientations or to geometric and arithmetic lemmas used to prove those statements. The axiom reports for the decision theorems list only `propext`, `Classical.choice` and `Quot.sound`. Theorem 1.1(2), the enlargement in Section 7, bit bounds and individual position algorithms have written proofs. The Lean code does not verify the Python implementation.

After `lake build`, check the independent import directly.

```sh
lake env lean -j1 -DwarningAsError=true StaggeredChecks.lean
```

## Paired crossings

[LayerCertificate](LayerCertificate.lean) proves the local rule of [Section 10](../paired-crossings.pdf). The hypotheses describe rectangles with individual packings, horizontal separation in each layer, reference heights and two checks between successive layers. At a common height $h$, a part extending above $h+1$ needs a continuation with the same horizontal interval. Any part above $h$ must miss each new interval starting at $h$. `Layers.sound` derives containment and separation for the combined list. When the sum is tight for area, `Layers.exact_count` proves both directions for real placements.

[PairedExamples](PairedExamples.lean) uses [affine layouts](AffineLayout.lean) to verify two families separately. Let $d=d_0+z$, $b=da+1$ with $z$ a natural number. For every $n$, the original real placement of $n$ tiles of size $a\times b$ on $Qb\times Rb$ exists exactly when $n\le T$.

| Theorem | $a$ | $d_0$ | $Q$ | $R$ | $T$ | Entries |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `PairedExamples.count5` | 44 | 10 | 79 | 259 | $205075+20461z$ | 80 |
| `PairedExamples.count6` | 47 | 11 | 86 | 323 | $306149+27778z$ | 74 |

Both closed record checks reduce in the kernel. The placement results use only `propext`, `Classical.choice` and `Quot.sound`. The arithmetic that constructs all the lists, the general height threshold and the running times have written proofs. To recheck the two files after `lake build`, run

```sh
lake env lean -j1 -DwarningAsError=true LayerCertificate.lean
lake env lean -j1 -DwarningAsError=true PairedExamples.lean
```

## Successive crossings

[Section 10](../successive-crossings.pdf) gives a second construction for six families. Put $d=d_0+z$, $b=da+1$ with $z$ a natural number. On a pallet $Qb\times Rb$ the theorem in each row says that the original real placement exists exactly for counts up to $T$. The tile dimensions are $a,b$ in either order.

| Theorem | $a$ | $d_0$ | $Q$ | $R$ | $T$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| `FiveMoves.count34` | 34 | 5 | 61 | 199 | $61052+12139z$ |
| `FiveMoves.count39` | 39 | 5 | 70 | 229 | $80561+16030z$ |
| `SevenMoves.count20` | 20 | 6 | 37 | 153 | $34249+5661z$ |
| `SevenMoves.count27` | 27 | 6 | 50 | 209 | $63087+10450z$ |
| `SevenMoves.count34` | 34 | 6 | 63 | 265 | $100661+16695z$ |
| `SevenMoves.count41` | 41 | 6 | 76 | 321 | $146971+24396z$ |

[AffineLayout](AffineLayout.lean) proves that checking constant and linear coefficients suffices for containment and pairwise separation at every $z$. Its `exact_count` theorem substitutes [grids and staircases](Blocks.lean), sums their counts and proves the upper bound using $QRb=aT+1$. The theorem `original` applies the same check with a common divisor and possibly nonzero wall remainders.

[FiveMoves](FiveMoves.lean) uses 32 grids and five groups of staircases per record. [SevenMoves](SevenMoves.lean) uses 48 grids and six groups. The closed record checks reduce in the kernel. The axiom reports for these theorems list only `propext`, `Classical.choice` and `Quot.sound`. The two constructions can arrange the tiles inside the boxes differently from the schedules in Sections 7 and 8. The formalization covers both bounds in the six families. The crossing inequalities and running times have written proofs.

After `lake build`, run

```sh
lake env lean -j1 -DwarningAsError=true AffineLayout.lean
lake env lean -j1 -DwarningAsError=true FiveMoves.lean
lake env lean -j1 -DwarningAsError=true SevenMoves.lean
```

## Horizontal ranks

[Proposition 7.1](../horizontal-ranks.pdf) treats $g\ge2,\ d\ge3$, with $a=4g+3,\ b=da+1,\ s=3g+2,\ t=4g-1$. The board is $(a+s)b$ by $(4a+t)b$. In the code $p=g-2$ and $z=d-3$.

* [StepRun](StepRun.lean) proves `capped` with an arbitrary limit on the number of vertical positions passed. The original `core` follows by setting the limit to a multiple of $b$.
* [Blocks](Blocks.lean) proves that substituting certified packings into disjoint rectangles is sound. The lemma `by_index` checks separation in an ordered list of cuts, then maps the cuts to distances. The lemma `criterion` uses the area bound and the packing to decide every requested count on a tight board.
* [FourMoves](FourMoves.lean) supplies the 21 grids and three staircases. The finite check on 24 index rectangles uses `decide`. The dimensions, coordinates and counts are polynomial identities in two unbounded parameters. The theorem `original` gives the equivalence for `RealPacks` after division by a positive common factor, including possible wall remainders. The theorem `example5661` decides every count on the $1196\times3266$ pallet for $15\times46$ tiles.

The rank exclusion, the order obstruction at 48,913, the general schedule and the bit complexity have written proofs. The Lean result covers the separate table construction and both bounds for its family. Its axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. After `lake build`, check the two new modules with

```sh
lake env lean -j1 -DwarningAsError=true Blocks.lean
lake env lean -j1 -DwarningAsError=true FourMoves.lean
```

## Multiples of the long side

Use the ordered lengths and the period counts of (1) in [the paper](../long-multiples.pdf). Each `original` theorem below starts from the real packing predicate with individual quarter turns, a positive common divisor of the tile lengths and hypotheses identifying the four reduced dimensions. The proofs allow the two pallet lengths to have remainders on division by that divisor.

* [LongMultiples](LongMultiples.lean) proves the one-tile interval of Theorem 1.1. Here the two period counts are written as $k+1,l+1$. The proof combines the earlier lower bound with strips and proves the area bound by counting cells.
* [StepRun](StepRun.lean) proves equality for $k\ge m$, $de\ge m$, $t>0$ in this order of the axes. The theorem `example1178` gives the exact decision on the $725\times325$ pallet with tiles $8\times25$.
* [Returns](Returns.lean) proves the sufficient direction of Theorem 1.2 for $m\le(k-1)l+1$, $de\ge m$, $t>0$ in this order. The proof maintains a horizontal cut with a one-unit height difference. The lemma `move` inserts five grids and `finish` inducts on the remaining ordinary steps, keeping track of the budget for returns. Theorem `example4658` is the equivalence for all requested counts on the first square of Example 1.3.

For the other order the user of the theorem can exchange the two walls. The general necessity argument, the backward constructions, the spatial obstruction in Proposition 7.1, the certificate verifier and the bit bounds are outside these formalizations. The axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. To repeat the checks after building, run

```sh
for mod in LongMultiples StepRun Returns
do
  lake env lean -j1 -DwarningAsError=true "$mod.lean" || exit 1
done
```

## One change in each line capacity

The following results are in `PalletLoading.OneChange`. The input parameters in (1) and (2) of the [paper](../one-change.pdf) are supplied as arithmetic hypotheses. The packing predicate `RealPacks` allows real coordinates and either orientation for each tile.

* [OneChange](OneChange.lean) proves the line formula, equivalence for two boards with the same parameters, and the two upper bounds. The common change of lengths for the upper bound uses the separating paths from [AxisChange](AxisChange.lean).
* [MarkedArray](MarkedArray.lean) checks the geometry of the marked array used in Proposition 5.2. Its `balanced_lower` gives the stated count after adding the rows at the top.
* [CapacityRange](CapacityRange.lean) proves Theorem 1.1(1). The result `interval_original` includes normalization, a sufficient condition and a necessary condition on the original five inputs, and a difference of at most one between the two bounds. The case of a full array when $d=1$ is included.
* [TwoSplit](TwoSplit.lean) proves both directions of Proposition 6.3. Under $p\ge q\ge6$, $d\ge2$, $t=3$, $s=p+z$ and $2p<3z<3p$, `split_original` gives an equivalence with the count test. The theorems `example369` and `example575` specialize to $519\times250$ with tiles $13\times27$ and $1007\times381$ with tiles $18\times37$.

The remaining exclusions, the general split and last-phase constructions, the certificate access algorithm and the complexity analysis have written proofs. Lean does not certify the Python software. To repeat the axiom checks after the build, run

```sh
for mod in OneChange MarkedArray CapacityRange TwoSplit
do
  lake env lean -j1 -DwarningAsError=true "$mod.lean" || exit 1
done
```

The reports list only `propext`, `Classical.choice` and `Quot.sound` or subsets of them.

## Matched intervals

Two exact results in the [matched intervals paper](../matched-intervals.pdf) reach `RealPacks` in both directions. The arguments start with unrestricted real coordinates in either orientation. Lower bounds use the same rectangle and disjointness predicates as the upper bounds.

* [OneSample.lean](OneSample.lean) proves Theorem 1.1. `PalletLoading.OneSample.complete` covers both values of the extra tile indicator, including the third grid when the inverse is the number of bands. `complete_original` lifts the result through division by a common factor of the two tile sides and floors the wall lengths. The parameters supply the arithmetic equalities displayed in the theorem. `example32`, `example48` and `example1139` prove the optima 26, 31 and 328.
* [FourArms.lean](FourArms.lean) proves Theorem 8.3 for $h=2$, $z=3$, $\lambda=4$, $g=t=k=1$, all $d\ge1$ and $j\ge0$. With $b=11d+4$, $H=6b+7$ and $W=(8+11j)b-2$, `PalletLoading.FourArms.sharp` gives $48d+20+jH$ for $11\times b$ tiles. `original` includes scaling and `example118` specializes to $118\times97$.
* [PacketProjection.lean](PacketProjection.lean) checks arithmetic of the projection and its bound on increments. [PacketOrder.lean](PacketOrder.lean) proves the obstruction for nine starts. [PacketProfile.lean](PacketProfile.lean) and [PacketBridge.lean](PacketBridge.lean) connect the column counts and residue restrictions to that obstruction. `PacketBridge.exclude` is used to exclude the next count in the family.

Run `lake build OneSample FourArms` or the full build above. The printed axiom checks on the two end results contain only `propext`, `Classical.choice` and `Quot.sound`. The proof of the general matching and order tests, the parameter search, Corollary 8.4, the full range of Theorem 8.3 and the bit costs remain on paper. The Lean proofs do not check Python or JavaScript execution.

## Sample order

[OrderedColumns.lean](OrderedColumns.lean) proves Theorem 1.2 of the [sample order paper](../sample-order.pdf) from arbitrary real placements in either orientation. In §2 the paper uses $d\ge3$. In the file, $d$ starts at zero and the tile sides are 9 and $b=9d+31$. The walls are $W=(5+9j)b+1$ and $H=8b+24$.

* `PalletLoading.OrderedColumns.progress` proves the bound on the sum of three clipped entries after one column. A rise of three requires the previous sum to be a multiple of three.
* `exclude` derives the full ordinary columns, the ordered flows and the horizontal prefix levels from a putative extra tile. The last sum would be nine but can be at most seven.
* `sharp` also proves the matching placement by four grids and an optional full extension. It gives `RealPacks` exactly for $n\le40d+151+jH$. The theorem `original` allows scaling by a common divisor and rounding both scaled walls down.

The default Lake build includes this module. Its axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. Theorems 1.1, 4.1 and 5.2, indexed verification and bit complexity are mathematical proofs in the paper. The Python code is checked separately.

## Band movements

[ZeroColumns.lean](ZeroColumns.lean) proves Theorem 1.1 of the [band movements paper](../band-moves.pdf). The file takes $d$ starting at zero, so the paper's parameter is $d+1$. In the namespace `PalletLoading.ZeroColumns`, the sides are 7 and $b=7d+10$, the walls are $W=(13+7j)b-4$, $H=8b-1$, and the count is $104d+141+jH$.

* `residue` proves that the number of columns with no width-$a$ tile is congruent to the pallet width modulo $a$ if every nonzero count has a common nonzero residue. It uses the change in active phases at each boundary.
* `exclude` derives the two column supports and their equality conditions from a putative extra tile. The four zero columns contradict `residue`.
* `sharp` checks the eight grids, the extension by a strip of width $7jb$ and the equivalence for every requested count, starting from real placements. `original` restores common scale and the floored pallet dimensions.

These theorems use only `propext`, `Classical.choice` and `Quot.sound`. The general two-size movement test, the indexed exchanges, the pass construction, complexity and Python verifier are outside this formalization.

## Interval selection

- [IntervalFlow](IntervalFlow.lean) proves `Rounding.round_net` by augmenting paths. `Rounding.intervals` selects a subfamily of multiplicity $J$ from multiplicity $zJ+\beta$ with $0\le\beta<z$. `Rounding.cheap` extracts a unit of an integral scaled demand at most at its average cost. `Rounding.layer` applies this to a circular coverage profile with two constant levels. In the paper, contraction of the exceptional positions and insertion of unit arcs reduce the original family to this profile. The Lean statements start with the profile.
- [ThreeProbes](ThreeProbes.lean) proves `ThreeProbes.original` from the original real-coordinate problem. For a common divisor $g>0$ of the tile dimensions, take the quotients of the two tile sides to be 7 and 17 in this order. With $\lfloor A/g\rfloor=164+119j,\ \lfloor B/g\rfloor=115$, a packing exists exactly when $n\le157+115j$. Orientation is independent for each tile. This route uses a seed layout of nine grids, an added strip, column inequalities, and parity at three probe columns.
- Both modules are default targets. Their printed proofs use only `propext`, `Classical.choice` and `Quot.sound`. The general application of the flow lemmas, the phase tests and the complexity bounds remain written proofs in the [paper](../intervals.pdf).

## Sampled phase words

- [WallWords](WallWords.lean) uses the existing `PhaseEquivalent` relation. `Words.invariant` proves that each equivalence preserves the reduced word. `Words.wall_bound` bounds the number of changes starting at the wall letter by twice the number of complete blocks allowed by the length. `Words.unique_boundary` separates different horizontal boundary indices below the modulus.
- [TwoTurns](TwoTurns.lean) proves `TwoTurns.original`. If $4\le a<b$ and $ad=b+1$, then after dividing out the common factor and flooring the walls the board $(3b+1+abj)\times(4b+3)$ admits the requested count exactly when $n\le12d+(4b+3)j$. The proof constructs the seven grids, checks all separations and uses the area bound for the reverse direction.
- Both modules are default Lake targets. Their dependency reports use only `propext`, `Classical.choice` and `Quot.sound`. The interpretation of selected rows as words, the two resizings, applications of sample bounds and bit complexity remain written arguments in the [paper](../wall-words.pdf).

## Circle covers

The new modules have separate conclusions. All use Lean 4.19.0, the pinned Mathlib revision and only `propext`, `Classical.choice` and `Quot.sound` in their printed axiom reports.

- [ArcExample](ArcExample.lean) proves `PalletLoading.Arc.sharp`. For all $j,n\ge0$, a real packing on $(131+522j)\times148$ with independent orientations of $18\times29$ tiles exists exactly when $n\le36+148j$. The proof constructs the packing and uses probe columns for the exclusion. `Arc.original` covers a common scale and both floored wall lengths.
- [CircleRoute](CircleRoute.lean) proves `PalletLoading.Circle.return_path`. A balance identity against integer potentials gives a return path using at most the given number of forward hops and at most one traversal of each exceptional unit link. [CircleCover](CircleCover.lean) proves `Circle.cover_bound` from the multiplicities of circular intervals. With an ordinary good position chosen as the cut it derives $D+vb+l\equiv r\pmod a$ for $v\le u$ and $l+r\le\lambda$.
- [ColumnSlopes](ColumnSlopes.lean) proves `PalletLoading.Slopes.sample_bound`. It uses minima over the indicated index ranges, the column congruences and bounds, and the differences of two sample totals. It proves $(zL+k\tau)\mu\ge\tau(mL-kF)$ without assuming a formula for the determinant.
- [HeightCases](HeightCases.lean) proves `PalletLoading.Height.height_cases`. With signed length $t$ coprime to $a\ge4$, $2\beta\ge a-2$, $\beta<m\le a$, $F>0$ and $a\mid F+mt$, either a split slope exists or residue one occurs by index $\beta$ for the opposite sign. If $m<a$, the latter branch gives the strict minimum or the two-gap arithmetic with one middle copy. `Height.bridge_cost` proves the phase and area identities for arbitrary multiplicities. This does not verify the geometry of the schedule.

These general lemmas are stated for abstract intervals or integer arrays. Except for the explicit family, the derivation from a packing, the other lemmas, the height theorem, the indexed algorithms and complexity bounds have written proofs in the [paper](../turns.pdf). Lean does not verify the Python implementation.

## Packing predicates used below

For the original five positive integers, `RealPacks W H a b n` in [CyclicGeometry](CyclicGeometry.lean) asks for $n$ tiles on a board of width $W$ and height $H$. Each tile chooses its own orientation and has real coordinates. [RealPalletLoading](RealPalletLoading.lean) proves that flooring the coordinates preserves feasibility. [Normalize](Normalize.lean) proves that dividing all lengths by the tile gcd and rounding the board dimensions down preserves the answer.

Two other definitions recur in the proofs. `FitsInto` in [AxisChange](AxisChange.lean) says that every nonnegative integer combination of the two lengths fitting under one wall still fits after a change of lengths and wall. `Cert` in [GridCertificate](GridCertificate.lean) bounds the number of separated rectangular grids and gives a lower bound on their total covered area. Within a grid all tiles have the same orientation.

## Recursive chains and five-block cuts

The [chain paper](../recursive-chains.pdf) asks what a finite tree of interleaved grids can certify. A run records a signed move, its multiplicity and an optional reference to an earlier child. A node can reuse a child in several gaps. The input to the reader is a list of typed nodes in child-first order.

- [ChainProgram](ChainProgram.lean) defines `PalletLoading.ChainRuns.verify` on the original five integers and a program, with an optional depth limit. [ChainVerification](ChainVerification.lean) proves `verify_sound`. Every acceptance gives a packing with independent orientations and real coordinates. The verifier computes with the multiplicities directly, without expanding a run into moves.
- [ChainGeometry](ChainGeometry.lean) gives the rectangles and gaps of a chain. [ChainOrder](ChainOrder.lean) proves that two simultaneous budgets characterize the existence of a feasible ordering. [ChainSound](ChainSound.lean) and [ChainRuns](ChainRuns.lean) build the layout, and [ChainDerivation](ChainDerivation.lean) relates its capacity and depth to the reader's summary.
- [ChainArithmetic](ChainArithmetic.lean), [ChainExtraction](ChainExtraction.lean) and [ChainEncoding](ChainEncoding.lean) recover a node from integral chain geometry. [ChainTable](ChainTable.lean) and [ChainComplete](ChainComplete.lean) combine the children. For positive inputs, `verify_iff` includes the depth condition and `verify_tree_iff` in [ChainTree](ChainTree.lean) gives equivalence to a finite chain tree of sufficient capacity on the board divided by the tile gcd, with both walls rounded down. This converse is specific to chain trees. The bounds on program length, fast indexing and optimization are written arguments.
- [ChainRunExamples](ChainRunExamples.lean) checks the Boolean reader on repeated moves, shared subtrees and a depth limit. One example passes at depth five and fails at depth four.

For a separation from unrestricted packing, take $b=3d+1$, $d\ge2$, $J\ge1$, $0\le r\le b-2$, $r\equiv2\pmod3$, $W=3Jb+1$ and $H=3b+r$. The tiles have sides $3,b$.

- `PalletLoading.Cuts.separation` in [CutSeparation](CutSeparation.lean) proves the maximum $JH$ under recursive first-order five-block cuts, even with the additional chain rule. The unrestricted maximum is $JH+1$ when $J\ge2$ and $r\ge5$, and $JH$ otherwise. On $43\times26$ with $3\times7$ tiles the two maxima are 52 and 53. [FiveBlockFamily](FiveBlockFamily.lean) supplies the unrestricted construction, [FiveBlockBoundary](FiveBlockBoundary.lean) handles the endpoints and [FiveBlockExamples](FiveBlockExamples.lean) transfers the result to the original dimensions.
- [CutPattern](CutPattern.lean) allows real cuts and degenerate pieces. [CutChain](CutChain.lean) permits arbitrary real packings in proper gaps of a chain leaf. [CutData](CutData.lean) and [CutWeights](CutWeights.lean) give the local losses, [CutWheel](CutWheel.lean) excludes a tight five-piece cut, and [CutCompose](CutCompose.lean) carries the restriction through the tree.
- [CutTrees](CutTrees.lean), [CutWitness](CutWitness.lean) and [CutPrograms](CutPrograms.lean) give the corresponding upper bound for every accepted program and a two-run witness of depth one. [CutInputs](CutInputs.lean) proves `originalProgram` and `originalReal` with either wall or tile order after gcd normalization. [CutSingle](CutSingle.lean) checks examples where the geometry of a gap matters even when its area suffices.

## Changes of scale and short rejection certificates

In the [scale bounds paper](../scale-bounds.pdf), a probe changes the two tile lengths on each axis and chooses a common modulus. A split counts how many tiles have each orientation. All probes must admit the **same** split.

- [SupportAxes](SupportAxes.lean) and [SupportBound](SupportBound.lean) derive the modular area inequalities from a real packing. [SupportPeak](SupportPeak.lean) evaluates a wall by Euclidean division. `wall_bits` in [SupportDepth](SupportDepth.lean) shows that twice the binary length of the first positive side suffices as a recursion limit for that evaluation.
- [SupportIntervals](SupportIntervals.lean) reduces a probe to an integer interval of possible counts. [SupportChecker](SupportChecker.lean) proves that two disjoint intervals suffice to witness failure of the entire family. An accepted probe pair rules out a packing.
- [SupportUnits](SupportUnits.lean), [SupportPositive](SupportPositive.lean) and [SupportPositivePairs](SupportPositivePairs.lean) reduce to positive probes with a choice of unit. [SupportClip](SupportClip.lean), [SupportSideClip](SupportSideClip.lean) and [SupportClosed](SupportClosed.lean) control ratios at the outer edges and on the boundaries of pieces. [SupportRays](SupportRays.lean), [SupportSigns](SupportSigns.lean), [SupportSize](SupportSize.lean) and [SupportBits](SupportBits.lean) give bounded representatives. [SupportCone](SupportCone.lean) and [SupportCompact](SupportCompact.lean) obtain bounds independent of the requested count.
- [SupportVertex](SupportVertex.lean), [SupportCell](SupportCell.lean) and [SupportArea](SupportArea.lean) give the field bound $N=WH$ when both orientations fit, and $N=WH+1$ otherwise. [SupportCode](SupportCode.lean) packs the pair into one natural number $c<4N^6$. `PalletLoading.Support.Code.check_iff` says that some code is accepted exactly when the modular tests admit no split. `sound` then excludes the original real packing. A failed code alone leaves the question open.

Several examples distinguish these conclusions.

- [SupportExample](SupportExample.lean) shows that 15 tiles of sides $3,4$ on $14\times13$ pass all common changes of length. Two independent probes impose incompatible orientation counts. [SupportGap](SupportGap.lean) and [SupportObstruction](SupportObstruction.lean) prove that the modular tests admit 35 tiles on $24\times22$ with sides $3,5$, while 34 is optimal. [SupportFamily](SupportFamily.lean) gives growing coprime examples of both phenomena.
- [SupportCover](SupportCover.lean) proves the optima 136 on $164\times135$ with $7\times23$ tiles and 27 on $39\times15$ with $4\times5$ tiles. [SupportInfimum](SupportInfimum.lean) finds the unattained infimum $86/3$ for the latter board's unrounded common modular bounds over equivalent profiles.
- [FloorScaling](FloorScaling.lean) treats multiplication and rounding. [PaperScale](PaperScale.lean) and [PaperLayout](PaperLayout.lean) prove that $1189\times841$ with sides $37,26$ and $868\times614$ with sides $27,19$ have the same answer at every count. Thirteen grids attain 1,038. [PaperProfiles](PaperProfiles.lean) characterizes this class by five comparisons and proves the componentwise minimum with the side labels fixed.

## Joint sampling

The [sampling paper](../sampled-scales.pdf) requires one pair of integer tables to work at all scales for each choice of unit. Each table records bounds on tile incidences on samples of parallel lines.

- [SampleTable](SampleTable.lean) derives simultaneous bounds from a placement. [SampleReal](SampleReal.lean) proves equivalence of rational and real scales. [SampleBarnes](SampleBarnes.lean) and [SampleOriginal](SampleOriginal.lean) recover the modular inequalities and the original sample constraints. [SampleBreak](SampleBreak.lean) and [SampleExtend](SampleExtend.lean) reduce each table pair to two adjacent entries.
- [SampleEndpoints](SampleEndpoints.lean), [SampleFinite](SampleFinite.lean) and [SampleSystems](SampleSystems.lean) give at most three systems in five natural variables when both orientations fit. The variables are one horizontal count and four table entries. The formal finite set of ratios can be exponentially large in the binary input. The paper gives the efficient selection of ratios.
- [SampleHelly](SampleHelly.lean), [SampleRows](SampleRows.lean), [SampleReject](SampleReject.lean) and [SampleSound](SampleSound.lean) give rejection witnesses with at most 32 indexed inequalities per system, hence at most 96 in total. The fixed bounds and branch conditions remain in force. [SampleCorrespondence](SampleCorrespondence.lean) connects the least-wall formulation to the formal tables. Its examples show why the four slopes must be validated. Positive slopes within the numerical bounds alone can give a false rejection.
- [SupportSample](SupportSample.lean) and [SupportSampleGap](SupportSampleGap.lean) show that 141 tiles of sides $7,12$ on the square of side 109 admit all horizontal counts from 66 to 75 under the modular tests. The optimum is 140. [SampleBoards](SampleBoards.lean), [SampleSplits](SampleSplits.lean) and [SampleSeparate](SampleSeparate.lean) compare the stronger tests, including the $214\times116$ board with $11\times17$ tiles and optimum 131. [SampleReplay](SampleReplay.lean) checks the slopes and the short lists of inequalities proving rejection at 141 and 132 on those two boards.
- [SampleGap](SampleGap.lean) gives a limitation of the joint test itself. On $37\times30$ with $3\times8$ tiles, the split $(18,28)$ passes at total 46 and every other split at that total fails. The true optimum is 45.

## Triangular widths and prescribed counts

In the [width profiles paper](../profile-splits.pdf), take $0<a<b\le W$, $P=\lfloor W/b\rfloor$ and $R=\lfloor W/a\rfloor$. A triangular width means that $bi+aj\le W$ implies $Ri+Pj\le PR$ for all nonnegative integer pairs. Write $P=gp$, $R=gr$ with $p,r$ coprime. A split $(k,l)$ uses $k$ horizontal tiles of width $b$ and $l$ vertical tiles of width $a$.

- [SampleLayers](SampleLayers.lean) connects labelled real placements and plans assembled by full cuts. [SampleFace](SampleFace.lean) and [SampleProgression](SampleProgression.lean) prove that the optimum is $g\max\{ri+pj:bi+aj\le H\}$. At that total the horizontal counts form an arithmetic progression of step $pr$, possibly a singleton. Every term has a four-grid construction. [SampleBoundary](SampleBoundary.lean) treats a boundary family where replacing one short tile in a full row by a long tile exceeds the width.
- [ProfileTimeline](ProfileTimeline.lean), [ProfileContract](ProfileContract.lean), [ProfileRanks](ProfileRanks.lean) and [ProfileChains](ProfileChains.lean) project to height intervals, remove a complete layer and assign selected intervals to lists. [ProfileExact](ProfileExact.lean), [ProfileSlots](ProfileSlots.lean), [ProfileMinus](ProfileMinus.lean), [ProfileMinusBuild](ProfileMinusBuild.lean) and [ProfileMinusCost](ProfileMinusCost.lean) establish the list criteria on either side of a multiple of $P$.
- [ProfileEconomy](ProfileEconomy.lean), [ProfileCandidates](ProfileCandidates.lean), [ProfileMinusCandidates](ProfileMinusCandidates.lean) and [ProfileClip](ProfileClip.lean) reduce the possible list bounds. [ProfileResidues](ProfileResidues.lean), [ProfileDescent](ProfileDescent.lean), [ProfilePair](ProfilePair.lean) and [ProfileHull](ProfileHull.lean) prove that a feasible integer total uses at most three distinct profiles with multiplicities. [ProfileMembership](ProfileMembership.lean) converts the list criteria into planar support inequalities.
- For $R\bmod P\in\{0,1,P-1\}$, [ProfileDecision](ProfileDecision.lean) and [ProfileCutoff](ProfileCutoff.lean) give at most two hull tests for **any** prescribed split. [ProfileTrim](ProfileTrim.lean), [ProfileGroups](ProfileGroups.lean), [ProfileNarrow](ProfileNarrow.lean) and [ProfileSeven](ProfileSeven.lean) prove that seven grids suffice. [ProfilePacket](ProfilePacket.lean), [ProfileRequest](ProfileRequest.lean) and [ProfileVerify](ProfileVerify.lean) give a Boolean reader checking the board hypothesis and a query with three profile pairs and their multiplicities. By `Packet.verify_count`, some split with $k+l=n$ has an accepted record exactly when the board meets the stated width and remainder conditions and admits $n$ tiles. Failure of those conditions leaves the packing question open.
- [ProfileProjection](ProfileProjection.lean) and [ProfileJoint](ProfileJoint.lean) identify the joint sample test with rounded height projections on a triangular width. [ProfileDivisible](ProfileDivisible.lean) gives a six-grid construction when $p\mid k$ and $r\mid l$ and the projected condition holds. [ProfileNine](ProfileNine.lean) and [ProfileLoss](ProfileLoss.lean) find exactly two impossible sampled splits at each total $8t,\ldots,9t-1$ on $9\times12t$ with $3\times4$ tiles, $t\ge1$. The optimum is $9t$. [ProfileReplay](ProfileReplay.lean) checks both cases needing the second query, altered records and a feasible example outside the guard.


### When a full cut loses a tile

A guillotine packing can be cut into individual tiles by repeatedly cutting one current rectangle from edge to edge. [FifteenCuts](FifteenCuts.lean) and [FifteenRealCuts](FifteenRealCuts.lean) show how to tighten a real cutting tree to integral dimensions. `supported_cut` and `optimal_cut` in [FifteenClassify](FifteenClassify.lean) give guillotine packings for feasible splits in the three remainder classes above and at every feasible optimal split on a triangular width.

- For $3\times5$ tiles on $15g\times13$, $g\ge1$, [FifteenSample](FifteenSample.lean) proves the optimum $13g$ and the sampled thresholds. [FifteenBands](FifteenBands.lean) and [FifteenRows](FifteenRows.lean) exclude the extra counts. [FifteenStates](FifteenStates.lean) and [FifteenSafe](FifteenSafe.lean) give a separate loss bound for cutting trees.
- [FifteenBlocks](FifteenBlocks.lean) gives the guillotine constructions. [FifteenGrid](FifteenGrid.lean) allows arbitrary separated grid rectangles, and [FifteenException](FifteenException.lean) constructs the exceptional layouts using eight grids. [FifteenExact](FifteenExact.lean) and [FifteenCount](FifteenCount.lean) show that the sampled test admits $g+1$ impossible splits. Exactly $g-1$ feasible splits require a non-guillotine packing. They are $(12g-9q-5,10q+5)$ for $1\le q<g$.
- [FifteenStretch](FifteenStretch.lean) and [FifteenGrow](FifteenGrow.lean) transport these conclusions to $(15gd+3g)\times(13d+2)$ with sides $3d,5d+1$ for integer $d>3g$. The examples include $(10,15)$ on $30\times13$ and its enlargement to $216\times93$. The general minimum-grid results in the paper use written proofs. The eight-grid construction here establishes an upper bound.

## A prescribed cell and one unit of waste

The [weighted vacancy paper](../weighted-vacancy.pdf) and the [one-vacancy note](../one-vacancy.md) distinguish a prescribed hole from the question of finding one.

- At a specified in-bounds unit cell, give finitely many integral placements nonnegative real weights. Require load zero at that cell and one at every other cell. [HoleCharge](HoleCharge.lean), [HoleInterior](HoleInterior.lean) and [HoleCoprime](HoleCoprime.lean) derive the residue, boundary and divisibility restrictions. [HoleArms](HoleArms.lean) and [HoleWheel](HoleWheel.lean) tile the four rectangles around an interior hole. [HoleDivision](HoleDivision.lean) and [HoleArrays](HoleArrays.lean) pass between grids and individual placements. [HoleRod](HoleRod.lean) handles a unit tile side, when boundary holes can occur.
- [HoleCriterion](HoleCriterion.lean) and [HoleAll](HoleAll.lean) prove that `fixed` recognizes exactly the integrally tileable masks for positive tile sides in either order. The weighted equations, an integral tiling and a tiling by at most eight grids are equivalent. [HoleReal](HoleReal.lean) gives the corresponding real-placement statement when $WH=nab+1$. This is an exact cover with one cell removed.
- If the site is free and $n>0$, some diagonal site $(t,t)$ suffices whenever there is a packing with one unit of waste. [HoleSearch](HoleSearch.lean) tests at most four residue candidates for sides greater than one. [HoleNormalize](HoleNormalize.lean) proves `single_iff` on the original inputs. Acceptance is equivalent to both a packing and one unit of waste **after** division by the tile gcd and flooring both walls. Outside that promise a false result leaves the original question open.
- [HoleAudit](HoleAudit.lean) and [HoleExamples](HoleExamples.lean) compare the statements with the explicit load equations and exercise the fixed and free cases. [HoleInterface](HoleInterface.lean) proves that `locate` returns a site shared by the weighted cover, real packing and grid certificate when the search succeeds under the area hypothesis. Its `geometric` lemma identifies disjoint open interiors with the four weak separations for positive sizes. `real_question` applies that equivalence to the original packing predicate.

## Reduction by waste and the binary reader

For positive inputs $A,B,u,v,n$, let $g=\gcd(u,v)$, $W=\lfloor A/g\rfloor$, $H=\lfloor B/g\rfloor$, and let $a,b$ be $u/g,v/g$ in increasing order. Put $K=\max(1,WH-nab)$ and $U=900(6K)^4$. An area deficit is rejected. Using a minimum value of one keeps the size bounds positive.

- In [KernelRaw](KernelRaw.lean), `PalletLoading.Waste.kernel_spec` returns an equivalent five-integer instance with positive fields, tile sides at most $6K$, and both walls and the count at most $U$. [KernelLength](KernelLength.lean) proves that every field fits in $21+4\ell(K)$ bits, where $\ell(K)$ is the number of binary digits of $K$. [KernelReduction](KernelReduction.lean) distinguishes arithmetic answers from an instance left for search.
- By `Waste.verify_iff` a real packing exists exactly when some accepted word has at most $2(U+K)$ bits. If arithmetic establishes feasibility, only the empty word is accepted. If arithmetic excludes a packing, every word is rejected. On a search instance, [KernelReader](KernelReader.lean) parses `00` and `01` as the two orientations and `10` as a vacancy. [KernelWord](KernelWord.lean) and [KernelComplete](KernelComplete.lean) place each symbol at the leftmost free cell of the lowest available row. The pair `11`, an incomplete pair, an overlap, a wrong count or an uncovered cell causes rejection.
- [KernelQuick](KernelQuick.lean) proves the optimized reader agrees with the original on every word. [KernelScans](KernelScans.lean) proves that `Quick.inspect` has the same Boolean answer. Its charge for the geometric phase is at most $300(L+1)^4$ for any word of $L$ bits. A pass over $s$ free cells costs $s+1$, with an allowance of eight passes per symbol and a separate charge for building the board. This is a reference count of cell scans. It excludes the cost of arithmetic and of executing Lean.
- [KernelAudit](KernelAudit.lean) and [KernelScope](KernelScope.lean) check the original real-coordinate interface. Every accepted word for a search instance of count $n'$ has exactly $2(n'+K)$ bits. If $K$ is polynomially bounded in the sum of the five binary lengths, `polynomial_waste` and `polynomial_scans` give polynomial bounds on witness length and scan charge. The [waste paper](../waste-kernel.pdf) distinguishes the Lean reduction from the Python algorithm. These results leave the complexity of unrestricted binary pallet loading open.

The proof of the reduction has three parts.

1. [KernelFill](KernelFill.lean) handles filling sums and perfect tilings. [KernelVacancy](KernelVacancy.lean), [KernelIndex](KernelIndex.lean), [KernelMap](KernelMap.lean) and [KernelTransport](KernelTransport.lean) control how tile intervals and vacancies change under a signed coordinate map. [KernelWalls](KernelWalls.lean), [KernelPeriod](KernelPeriod.lean) and [KernelChange](KernelChange.lean) preserve the waste and the number of full tile-area periods on both axes.
2. [KernelFarey](KernelFarey.lean), [KernelGap](KernelGap.lean) and [KernelAccelerate](KernelAccelerate.lean) obtain the neighboring fractions used to reduce the tile sides. [KernelPlan](KernelPlan.lean) checks the arithmetic record and [KernelCanonical](KernelCanonical.lean) chooses it from the input.
3. [KernelWalk](KernelWalk.lean) and [KernelSweep](KernelSweep.lean) express a placement by advances of a boundary. [KernelMixed](KernelMixed.lean) groups the boundary into bands after a vacancy-free sweep. [KernelPhase](KernelPhase.lean) and [KernelSignal](KernelSignal.lean) give the phase constraints. [KernelRelay](KernelRelay.lean), [KernelSort](KernelSort.lean), [KernelParallel](KernelParallel.lean) and [KernelRapid](KernelRapid.lean) connect the bands. [KernelPeel](KernelPeel.lean) and [KernelWidth](KernelWidth.lean) shorten and extend the board by whole periods. [KernelBound](KernelBound.lean) and [KernelSize](KernelSize.lean) give the numerical bounds in the remaining cases.

The examples give both exact counts and limits on the reader.

- [KernelExamples](KernelExamples.lean) proves that 40,405 tiles of sides $100,101$ fit on $20\,101\times20\,302$ and a further tile is impossible. It also checks eleven grids and the existence of a 127-symbol word on the $56\times67$ board with $5\times6$ tiles.
- [KernelQuartic](KernelQuartic.lean) exhibits feasible inputs left unchanged for search where every accepted word has at least $1682K^4$ bits. [KernelTriple](KernelTriple.lean) verifies a list of three nonempty separated grids covering exactly the requested tile area for the same family. The lower bound is specific to this reader.
- For coprime $a,b>2$, [KernelObstruction](KernelObstruction.lean) proves that the optimum on $(mab+1)\times(ab+1)$ is $m(ab+1)$. For $a=2$ with positive odd $b$ and $m\ge1$, [KernelBoundary](KernelBoundary.lean) proves that the optimum increases to $m(2b+1)+1$ on that board.

## Binary verification cost

The verifier accepts five finite lists of bits and one certificate. The least significant bit of each integer comes first. Zeros appended to an integer are allowed. A zero input value, including an empty field, is rejected. Let $L$ be the number of bits supplied across all five fields, $m$ the number in the certificate and $J=L+m+1$. These bounds cover rejections as well as acceptances.

| Quantity | Bound |
|---|---|
| Number of actions | $P J^4$ |
| Maximum signed width, including addresses | $Q J$ |
| Charge, equal to actions times the square of the width | $P Q^2 J^6$ |

Here $P=4096(512\cdot400000000000^2+1)^2$ and $Q=65\cdot200000000000$. The large constants account for repeated subexpressions. The charge belongs to the register model in the files. It includes the binary loader, arithmetic, word parser and geometric check. It does not measure the Lean compiler, a particular processor or the cost of running the external audit.

- [RAMCircuit](RAMCircuit.lean) and [RAMProgram](RAMProgram.lean) give the expression grammar and the arithmetic front end. [RAMEuclid](RAMEuclid.lean) and [RAMStair](RAMStair.lean) account for all iterations of the Euclidean and accelerated interval algorithms. [RAMListReader](RAMListReader.lean) relates the ordered cell list to the finite-set check. [RAMBinary](RAMBinary.lean) handles the five fields.
- [RAMVerifier](RAMVerifier.lean) gives a first, degree-eight charge bound. [ChargeSix](ChargeSix.lean) bounds the width linearly. In [ArticleAudit](ArticleAudit.lean), `PalletLoading.Waste.RAM.Article.scale` proves all three displayed bounds and the implication to a packing with real coordinates. Its companion `Article.restricted` proves the following equivalence for positive inputs satisfying $K\le CL^d$ in the convention above. A packing exists if and only if a certificate of at most $M=2332802\, C^4L^{4d}$ bits is accepted with charge at most $P Q^2(L+M+1)^6$.
- [ChargeAttempts](ChargeAttempts.lean), [ChargeFamily](ChargeFamily.lean) and [ChargeLower](ChargeLower.lean) give a matching order of growth. For every $J\ge29$, `Lower.combined` gives an accepted example at exactly that combined length plus one, with charge at least $32J^6/21^6$. It uses leading zeros in some binary fields. The lower bound is specific to this charging model. The [paper](../word-cost.pdf) gives a separate written upper bound using a multitape machine.
- For fixed $C,d$ this gives polynomial bounds in $L$. For unrestricted $K$, even the sixth-degree bound is in the **combined** length. [KernelQuartic](KernelQuartic.lean) explains why one cannot simply substitute a polynomial in $L$ for $K$ in this reader.

Run the following from this directory after the Lake build.

```sh
set -eo pipefail
python3 -B audit_ram.py | lake env lean -j1 -DwarningAsError=true --run RAMReplay.lean
python3 -B audit_binary.py | lake env lean -j1 -DwarningAsError=true --run RAMBinaryReplay.lean
python3 -B check_word_cost.py
```

The [register replay](RAMReplay.lean) matched [1,180 records](audit_ram.py), with 189 accepted words. The [binary replay](RAMBinaryReplay.lean) matched [1,280 records](audit_binary.py), including the same 1,180 cases, with 199 accepted codes and input lengths up to 17,609 bits. The [example checks](check_word_cost.py) exercise the arithmetic coefficients and the two readers. The JSON parsers, Python oracles and test generators are outside the formal equivalence.

## Central residues and a single bit string

For the following family, Lean connects arbitrary real placements all the way to one finite binary input to the verifier. Use the [physical five-integer predicate](CyclicGeometry.lean). Divide by the tile gcd and floor the walls. Allow both wall orders, either tile order, and any remainders lost in the flooring. The reduced board has

$$
 a=19,\quad b=19d+2,\quad W=Qb-30,\quad H=15b-7,
 \qquad d\ge3,\quad Q\ge128,\quad Q\equiv14\pmod{19}.
$$

The result is the equivalence of the following three statements for any positive requested count $n$.

1. A packing exists in the original units, with independently chosen orientations and pairwise disjoint interiors.
2. The count satisfies $n\le\lfloor WH/(19b)\rfloor-1$.
3. The bit reader accepts some single string of at most $5+52(\ell(A)+\ell(B))$ bits, where $A,B$ are the original walls and $\ell$ counts binary digits.

| Link in the proof | Lean entry |
|---|---|
| Twenty-six grids suffice for the lower count, with scaling and a possible transpose | [CentralPlan](CentralPlan.lean), [CentralReader](CentralReader.lean) |
| An arbitrary hypothetical placement at the area floor gives the sampled column constraints | [CentralUpper](CentralUpper.lean) |
| Select a layer, account for the cost of each crossing and force a contradiction | [BlockCut](BlockCut.lean), [PeakCover](PeakCover.lean), [PeakAssembly](PeakAssembly.lean) |
| Exact physical optimum, equivalence to 26 grid boxes, and the large numerical example | [PeakOptimal](PeakOptimal.lean) |
| Recognition of the family on the original integers | [PeakReader](PeakReader.lean) |
| Packing and reading the fields, including rejection of trailing data | [PeakBinary](PeakBinary.lean), [PeakFields](PeakFields.lean), [PeakStream](PeakStream.lean) |
| Equivalence on the recognized inputs and rejection of every word for tile 2,258,328,796,833 | [PeakDecision](PeakDecision.lean) |

The [short proof](peak-proof.md) explains the upper argument. This is a second derivation of the fixed short-side subfamily of [the article](../central-hits.pdf). The variable short-side theorem has a written proof. The [certificate format](../peak-bits.md) and [literal string](../peak-26.bits) give a concrete example. The Python file reader and the bit-time analysis are separate from the Lean equivalence. In particular a Lean computation of one example is only a replay. The universal results above are proved independently of that computation.

The 22 modules through PeakDecision contain 115 requested axiom reports. All report only subsets of the standard three foundations listed below. The example needs 42 bits for a horizontal coordinate and 19 for a vertical one. After building the project, use the source path including its directory so Lean can resolve the adjacent data file.

~~~sh
lake env lean -DwarningAsError=true "$PWD/PeakReplay.lean"
~~~

The [replay](PeakReplay.lean) has seven executable checks including the 3,177-bit witness, a nonbinary character and incorrect lengths.

## Staircase records and prescribed counts

A record describes a progression of rectangular grids. At each step the grid moves horizontally by a fixed integer, rises by one long side, and changes its number of columns by a fixed integer. The horizontal change and the change in the number of columns may be negative. The arithmetic tests in the [reader](../stair_records.py) compare whole progressions without listing their grids.

For $a=(d-1)g+1$, $b=dg+1$, $W=dga$, $H=db+a$, with $d\ge3$ and $g\ge1$, two distinct questions matter. A **split** prescribes both the horizontal count $k$ and the vertical count $l$. The five integers in TOPP 55 prescribe only their sum.

The 71 staircase modules through [StairOptimal](StairOptimal.lean) prove a separation at each of the two sharp record counts, four and five. For each count, arbitrarily large instances have a prescribed split at which the minimum number of grids and the loss from allowing full cuts only both exceed any chosen polynomial in the input length. The theorem exhibits a shortest record list that simultaneously attains the grid minimum with short fields. Other encodings can be longer. [StairClassification](StairClassification.lean) contains the divisibility distinction. The formal unrestricted optimum for those examples is $k+l+1$. The split with the costly representation is one tile below this value, and another split gives the same total in just two grids.

The [paper](../stair-records.pdf) and [replay](../replay-stairs.md) distinguish these quantifiers. The full column formulas at the end of Proposition 3.3 and the simultaneous bounds of eight and seven records for arbitrary splits in Proposition 5.4 are left as written proofs in this release. This result does not bound the complexity of every representation of a five-integer YES instance.

## The four-grid word

[CornerWord.lean](CornerWord.lean) checks up to four complete rectangular grids on the physical board. In the namespace `PalletLoading.CornerWord`, `sound` proves `RealPacks W H a b n` whenever the checker accepts and the tile sides are positive. For a positive request, `complete_iff` makes the existence of an accepted bit vector equivalent to an integer-origin grid certificate of capacity at least $n$ with at most four grids. Excess tiles may be discarded.

The three-bit header gives the number of records. Write $h$ for the bit length of the larger wall. Each record contains four $h$-bit fields and a turn bit. The theorems `check_iff` and `length_bound` enforce length and give the upper bound $3+4(4h+1)$. The writing lemmas provide the converse from valid grid records. Conversion of a real grid packing to integer corners, the maximum over four grids, the gap formula, bit complexity and the Python reader are outside the formalized part.

Run this after `lake build` from the Lean directory. The absolute path matters because the example file is included by a path relative to this module.

~~~sh
lake env lean -j1 -DwarningAsError=true "$PWD/CornerReplay.lean"
~~~

The seven guards in [CornerReplay.lean](CornerReplay.lean) read the actual [78 characters](../corner-83.bits). They check the length, acceptance at 83 tiles and rejection at 84, along with four malformed inputs. The negative test at 84 concerns this word. [Another layout](../corner-grids.md) attains 84.

## Two bounds on a lifted walk

[WideWalk.lean](WideWalk.lean) formalizes the individual inequalities in [Lemma 4.1](../wide-windings.pdf). A walk is built by tile steps, signed unit joins, changes of the turn index and charged or uncharged extra units. For an endpoint $jb-D$ with final index $j-1$, let $d$ count joins and $c$ count charged extra units. Assume $d<L-y$. In `PalletLoading.Wide.Walk` the two conclusions use different charging rules.

- `marked` gives $(1-B)y\le c+d$ when $j-T=zB+u$ with $0\le u<z$.
- `middle` gives $P+s\le c+d$ for $j<T$ and $s\le L-y$.

The written proof extracts a walk from the packing and supplies $d\le\lambda$. Insert index advances before the extra units and at the end. Their indices occur in nondecreasing order. Replacing $d$ by $\lambda$ gives the paper's bounds. Extraction, the aggregate comparison of supply with demand and construction of packings remain written arguments. Both Lean modules are in the default build. The reported dependencies of the two walk theorems and the four-grid results are subsets of `propext`, `Classical.choice` and `Quot.sound`.

## Reproducing the additional checks

Run `lake build` in this directory first. The [Lake configuration](lakefile.toml) includes the main results and their imports, including the theorem replays in [SampleReplay](SampleReplay.lean) and [ProfileReplay](ProfileReplay.lean). The build checks those proofs directly. The commands below cover the additional files outside the default build. The printed axiom dependencies for these results use only `propext`, `Classical.choice` and `Quot.sound`.

The following files reopen the public statements, print axiom dependencies or test additional examples. [CutAudit](CutAudit.lean) checks the cut and chain implications, and [CutReplay](CutReplay.lean) covers fractional cuts, collapsing edges and a chain with an unrestricted gap. [SupportAudit](SupportAudit.lean), [SupportAdvancedAudit](SupportAdvancedAudit.lean) and [SupportCodeAudit](SupportCodeAudit.lean) check the scale theorems, interfaces and examples, including the field bound when neither orientation fits.

```sh
for mod in CutAudit CutReplay SupportAudit SupportAdvancedAudit SupportCodeAudit
do
  lake env lean -j1 -DwarningAsError=true "$mod.lean" || exit 1
done
```

The following commands use Bash and Python 3.10 or later with assertions enabled. Run them from this directory. The Python programs write one JSON record per line. The shell checks both sides of each pipeline.

```sh
set -eo pipefail
python3 -B ../audit_chain_lean.py | lake env lean -j1 --run ChainCrossCheck.lean
lake env lean -j1 --run ProgramReplay.lean
python3 -B audit_support.py | lake env lean -j1 --run SupportReplay.lean
python3 -B audit_code.py | lake env lean -j1 --run SupportCodeReplay.lean
python3 -B audit_holes.py .. | lake env lean -j1 --run HoleReplay.lean
python3 -B audit_kernel.py | lake env lean -j1 --run KernelReplay.lean
python3 -B audit_scans.py | lake env lean -j1 --run KernelScanReplay.lean
```

- [The chain generator](../audit_chain_lean.py) and [ChainCrossCheck](ChainCrossCheck.lean) compare acceptance, capacity and depth with the [Python reader](../chain_records.py). [ProgramReplay](ProgramReplay.lean) generates its own two-run examples.
- [The support generator](audit_support.py) and [SupportReplay](SupportReplay.lean) compare wall values, count intervals and probe pairs. [The code generator](audit_code.py) and [SupportCodeReplay](SupportCodeReplay.lean) check the single-number reader and decoded fields.
- [The hole generator](audit_holes.py) takes `..` to locate [one_vacancy.py](../one_vacancy.py). [HoleReplay](HoleReplay.lean) compares the mask and five-input decisions.
- [The kernel generator](audit_kernel.py) and [KernelReplay](KernelReplay.lean) compare reduction outputs and word decisions. [The scan generator](audit_scans.py) and [KernelScanReplay](KernelScanReplay.lean) compare answers and charges with a separate implementation using sets of cells.

The two chain checks compare 4,746 and 58,560 decisions respectively. The support checks include 4,152 probe pairs and 2,883 codes. The last three commands compare 32,500 cases for a vacancy, 672 reduction records and 1,000 scan records.

These finite comparisons check agreement on the generated cases. The Lean theorems supply the universal implications. The Python implementations are tested by comparison. The formal cost results apply to the specified Lean verifier and its register model.

## Direct checks

Run the direct admission checks after the default build.

```sh
lake env lean -DwarningAsError=true Acceptance.lean
lake env lean -DwarningAsError=true Normalize.lean
lake env lean -DwarningAsError=true FullGrid.lean
lake env lean -DwarningAsError=true BarBound.lean
lake env lean -DwarningAsError=true TightArray.lean
lake env lean -DwarningAsError=true AxisChange.lean
lake env lean -DwarningAsError=true FixedSide.lean
lake env lean -DwarningAsError=true ThreeColumns.lean
lake env lean -DwarningAsError=true ThreeExcluded.lean
lake env lean -DwarningAsError=true ThreeSquares.lean
lake env lean -DwarningAsError=true FrameLarge.lean
lake env lean -DwarningAsError=true SamplePeaks.lean
lake env lean -DwarningAsError=true TwoBandExample.lean
for mod in IntervalFlow ThreeProbes WallWords TwoTurns ArcExample CircleRoute CircleCover ColumnSlopes HeightCases SignedGeometry SignedBoxes SignedPeriod SignedEquality BarProgression LowVacancy NineGrids BandAcceptance
do
  lake env lean -DwarningAsError=true "$mod.lean" || exit 1
done
```

The reports for `check_array`, `normalize_gcd`, `original_array`, `bar_lower`, `Good.tight`, `original_tight`, `full_short_grid`, `no_higher_count`, `change`, `original`, `profiles`, `transfer`, `equivalent`, `mixed_levels`, `Cert.sound`, `lift`, `compact_bound`, `fixed_side`, `original_fixed`, `thin_low`, `thin_high`, `square_62`, `cuts`, `large_exact`, `repeat_original`, `two_periods`, `nine_exact`, `original_example` and `square` list only `propext`, `Classical.choice` and `Quot.sound`. No admitted proofs or problem-specific axioms are used. These theorems establish mathematical equivalence. Computing the parameters by modular inverses, polynomial bit time, the remaining parts of the exact strip algorithms, one-axis width savings, the uniform Barnes range and the remaining results in the [uniform bounds paper](../pallet.pdf) are outside this formalization.
