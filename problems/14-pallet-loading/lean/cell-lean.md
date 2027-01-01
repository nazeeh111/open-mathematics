# Lean supplement for four-sided windows

## Which claim can a reader check?

The [paper](../four-sides.pdf) asks which orders of the contacts on the four sides of a small rectangle admit a tiling. Each admissible order determines the interior tiles. A potential obstacle is that checking one interior cell can read four comparisons at once. The [formal argument](CellProbe.lean) proves that the relevant test is exactly a conjunction of exclusions on at most two comparisons each. The [Lean compiler](CellCompile.lean) actually constructs such clauses.

The basic declarations are in `PalletLoading.Cells`. The ordered-window proof also uses its `Section` namespace. In these files, a choice or a threshold is a Boolean. Orientation false denotes the first type. A false side index denotes the near end of an axis. A true side index denotes the far end.

## From four comparisons to pairs

- [CellPairs](CellPairs.lean) proves `binary_iff`. A predicate is expressible by exclusions of at most two values exactly when any assignment supported on every pair by accepted assignments is itself accepted. Including the constant comparison allows an empty clause or a unit clause.
- [CellAxis](CellAxis.lean) represents one axis by two signed or constant comparisons, two endpoint indicators and two arbitrary threshold tables. The checks are the sum of the thresholds plus the dummy count, the absence of ordinary starts at dummy or unavailable slots and the perpendicular pins for every possible candidate where the comparison varies. In `BothVary.on`, variation of both thresholds forces each indicator on the other axis to be true whenever its comparison is variable. In `BothVary.wall`, simultaneous variation of both thresholds on each axis forces one constant comparison on each axis.
- [CellProduct](CellProduct.lean) proves the southwest arithmetic identity and the four inequalities for the product of two binary thresholds. After substituting the two count identities, each inequality uses at most one comparison on either axis.
- [CellProbe](CellProbe.lean) proves `binary_probe` for the conjunction of these checks and the compatibility equation. The proof covers fixed and variable thresholds, arbitrary signs and repeated keys.
- [CellClauses](CellClauses.lean) proves `compile_iff` for any Boolean predicate determined by its listed keys and admitting the pair characterization. [CellCompile](CellCompile.lean) proves `clauses_exact` for the interior probe. With $k$ keys the compiler enumerates $2^k$ rows and $4(k+1)^2$ candidate exclusions, including repetitions. Here $k\le4$ by `probe_width`.

## Recovering starts and checking the tiling

- [CellPeriods](CellPeriods.lean) proves unique representation below one period, the telescoping difference identities and the arithmetic of reflection. One period means $ab$ for the coprime lengths $a,b$.
- [CellLine](CellLine.lean) takes an interval partition as a list of pieces with the correct cumulative starts. A given length and starting residue occur at most once. Its `near_pin` and `far_pin` use an addressed dummy on the perpendicular line and the rule selecting interior starts at a probe. The latter also requires the residue of a present tile and a probe at least $a+b$ short of the far wall.
- [CellEnds](CellEnds.lean) proves `Line.two_ends`. It counts all addressed pieces, dummies included, by two endpoint representability tests. [CellIncidence](CellIncidence.lean) proves `Axis.count_of_line`, turning this count into the sum of the two ordinary bits and two dummy bits when the supplied endpoints and bits agree with the partition.
- [CellRanks](CellRanks.lean) proves `Line.rank_test`. When the two residues used for the ranks are correct and represented by their least nonnegative values, a matching interval occurs exactly when the two ranks plus one sum to less than the modulus.
- [CellMonotone](CellMonotone.lean) proves the necessity of taking the maximum with the terminal ranks from the fit of a common tile. It proves `binary_step` for arbitrary increasing two-input gates when a positive variable comparison persists to the next variable comparison on the same side of a step. [CellOrigins](CellOrigins.lean) proves `binary_progression` and `recover_origin`. A present slot with a feasible residue, positive tile extent, monotonicity and true late thresholds determines exactly one start.
- [CellConvolution](CellConvolution.lean) proves injectivity of the southwest triangular transform, the rectangle formula and both tile formulas for signed arrays. [CellCoverage](CellCoverage.lean) proves `exact_cover`. Take any two lists of fitting tile origins with distinct slots within each list. Their southwest tests at all cells are equivalent to their cell counts plus a prescribed signed array being exactly one everywhere. The statement permits negative remainders before the check.

[CellTables](CellTables.lean) proves `table_unique`. Two nonnegative slot tables with minimum zero that give the same two-dimensional cyclic consecutive sums up to uniform offsets agree on all residue classes. The formal statement indexes each cyclic interval at the start of the window.

## From the physical window to the virtual rows

The next results in `PalletLoading.Cells.Section` start with the actual interior rectangles, corner sizes and four side lists **in a proposed order**. Each contact gives its length choice, starting point and depth. A side list is checked to be an interval partition between its corners, or an empty wall with both corners zero. Proper side data require the dimensions to fit and the descriptions of the corners to agree between adjacent sides. `Tiling.cover` asserts exactly one covering at every unit cell, counting the corners once.

1. [CellPartition](CellPartition.lean) proves `partition_iff`. A list of fitting intervals can be arranged to partition a given range exactly when its cell count is the difference of the two endpoint steps. The proof removes the unique interval at the first cell and recurses. Reversed endpoints are excluded by the signed equation.
2. [CellTapes](CellTapes.lean) defines the side data. [CellDummies](CellDummies.lean) transforms whole tiles and horizontal contacts. [CellBorders](CellBorders.lean) handles vertical sides together with their corners. The number of selected vertical contacts is a difference of reachability indicators, so one contact or one of the corners gives the side exclusion.
3. [CellVirtual](CellVirtual.lean) proves `virtual_line` and `virtual_blank`. Each nonblank row admits an actual ordered partition using all the selected footprints and dummy intervals. A blank row has no such footprints or dummies. The proof needs height below one period, with no width bound at this stage.
4. [CellSlots](CellSlots.lean) proves `no_repeated_slot`. When both spans are below one period, two occurrences of a slot would appear in a single virtual row at the larger bottom coordinate. Their repeated start residue contradicts the interval partition theorem.
5. [CellFrame](CellFrame.lean) proves `frame_iff`. Given proper side data and fitting interior tiles, exact single coverage of the window is equivalent to distinct interior slots in each orientation together with every southwest array equality. This derives the needed distinctness in the forward direction. The theorem has no hypothesis that the proposed pieces avoid overlap.
6. [CellRows](CellRows.lean) computes the two ends, blank flag and list of pieces in a virtual row. The theorem `computed_row` proves that on a tiling the list is empty on a blank row, and otherwise has a permutation giving the stated partition. [CellRowReplay](CellRowReplay.lean) supplies the numerical interface.

## Why an unchosen contact can force a start

[CellMirror](CellMirror.lean) and [CellPins](CellPins.lean) show that reflection and transposition preserve the entire physical tiling predicate. The four results `lower_pin`, `upper_pin`, `left_pin` and `right_pin` apply to an interior tile and a contact of matching orientation and residue in an actual covering. Failure of the corresponding reachability test at a near side forces the tile to start after the probe. Failure of the reflected test in the deep range forces the tile to start at or before it. The contact need not have won the comparison. The proofs use the derived virtual partition.

[CellContacts](CellContacts.lean) proves the start formula, residue invariance and selection rule for a contact whose index and number of opposite predecessors are supplied by a prefix of the ordered side. `Placed.only` identifies the selected candidate below one period. `terminal_fixed` shows that when two candidates compete their probe is at least the sum of the tile lengths from the far end. `hit_persists` preserves selection along the progression.

## Reproduction and scope

After building the library in this directory, run the numerical replay.

~~~sh
python3 -B ../audit_cell_lean.py
python3 -B ../audit_virtual_lean.py
python3 -B ../audit_cell_pins.py
~~~

[CellExamples](CellExamples.lean), [CellRowExamples](CellRowExamples.lean) and [CellPinExamples](CellPinExamples.lean) report dependencies confined to `propext`, `Classical.choice` and `Quot.sound`. The [Python check](../audit_cell_lean.py) sends local data to [CellReplay](CellReplay.lean). It compares both direct and compiled answers and the number of excluded pairs against independent enumeration. The run covers 522 distinct tests on 8,352 assignments. The data include 162 tests extracted from 72 windows and 360 additional synthetic tests. Direct convolution of the prescribed cells checks 44,585 cell positions and 6,887 interior probes, including all twelve admissible orders of the opening example.

The [row audit](../audit_virtual_lean.py) checks the windows under complete boundary orders in both directions. The Lean reader agrees on 44,453 numerical fields in 3,700 rows, including 21 blank rows and 6,222 dummies. In 1,019 selections the physical tile lies below the row being tested.

The [contact audit](../audit_cell_pins.py) checks 14,672 side positions, 346 competing pairs and 1,776 forced thresholds on the same ordered windows. In 62 of these threshold checks the contact loses the comparison evaluated at the tile's transverse origin.

The [mixed residue extension](mixed-lean.md) now derives both slot tables across changing side orders, proves uniqueness for fixed orders, and shows that two comparisons determine all the addressed thresholds at a given probe. Identifying all compiler inputs with the geometric tests across all interleavings, solving the assembled clauses, verifying the Python solver and proving the global bit complexity remain outside the formal result. The numerical replays are finite.
