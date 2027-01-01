# One sheet, six cuboids

A single connected sheet of **6,802 unit squares** folds into six different boxes. Each folding uses every square exactly once. You can verify all six from the shape of the sheet and the positions of just three vertices per box.

Run this from `sevenfold/` with Python 3.10 or newer. No packages are required.

```sh
python3 -B walk.py certificates/six-6802-seeds.json --minimum 6
```

> Reconstructed 6 cuboids, checking 6,802 cells and 10,118 joins each.

[![Six readings of the same strip of paper. The labels give the six box dimensions. Dark squares move to different places while the outline stays fixed.](six-boxes.svg)](six-boxes.svg)

*The same part of the sheet in every row.* White and light grey mark the two broad faces. Dark squares wrap around the four narrow sides. At left, the broad faces are drawn at equal length to compare their proportions. [Regenerate the drawing](illustrate.py) directly from the vertex certificate.

## Which boxes fit?

All six boxes have the same surface area. So do forty other integer triples. The [complete grid search](certificates/six-6802-census.txt) tries each possible position and outward orientation of the starting square on all 46 boxes. Exactly six pass.

The dimensions, in drawing order, are **1 × 5 × 566**, **1 × 8 × 377**, **1 × 13 × 242**, **1 × 17 × 188**, **1 × 26 × 125** and **1 × 41 × 80**.

The sheet uses **3,450 fewer squares** than the [10,252-square six-box example in Uehara’s collection](https://github.com/RyuheiUehara/common-box-folding-nets/blob/a6c4555544f54a39771cad7eb99f725e216c8265/six-box-net-10252-folding-en.html). We make no claim that 6,802 is minimal. This project certifies six boxes for a single disk. Finding one disk for seven remains open here.

The checks verify a gap-free, single covering with agreement along every join. They make no claim about motion during folding.

## Can one sheet cover arbitrarily many boxes?

[Section 5 of Demaine et al.](https://arxiv.org/pdf/2611.04246#page=9) asks whether for every positive integer *k* there is a common net for at least *k* different boxes.

**One disk has a uniform bound in the grid model.** Trace its boundary on the folded box. Every cut appears twice, in opposite directions. Once those two passages are paired, they determine the intrinsic surface. The eight corners limit how this pairing can branch. [The Lean proof](formal/EdgeMap.lean) gives a bound below $10^{100}$, independent of the size of the sheet.

**Two pieces suffice for arbitrarily many boxes.** Choose an odd integer *M* greater than one. Assign each whole prime power in *M* to either *d* or *e*. This gives all coprime factorizations *de* = *M*. Every new distinct prime doubles the number of boxes.

| Generator | Two congruent pieces | Dimensions for each factorization |
| --- | --- | --- |
| [two.py](two.py) | Translated strips, 6·*M* − 1 cells each | 1 × (3·*d* − 1) × (2·*e* − 1) |
| [snakes.py](snakes.py) | Reflected paths, 8·*M* − 1 cells each | 1 × (2·*d* − 1) × (4·*e* − 1) |

For *M* = 105 = 3 × 5 × 7, each pair covers eight boxes. Joining the pieces changes the problem. The [strip census](certificates/join-105-census.txt) leaves at most two grid targets per placement. The [path census](certificates/paths-105-census.txt) leaves at most one. Both bounds are attained.

```sh
out=$(mktemp -d)
python3 -B two.py --k 8 > "$out/strips.json"
python3 -B verify.py "$out/strips.json" --pieces 2 --minimum 8
python3 -B snakes.py --k 8 > "$out/paths.json"
python3 -B physical.py "$out/paths.json" --pieces 2 --minimum 8 --mirror
python3 -B join.py 105 > "$out/joined.json"
python3 -B walk.py "$out/joined.json" --minimum 2
```

## Seven boxes, pair by pair

At area 418 the [diagonal construction](diagonal.py) covers seven boxes with **a 404-square disk and 14 loose squares**. Its central strip has 314 squares. Keep that strip and pick any two boxes. You can complete it to a single disk for the pair. No grid completion of that strip works for three.

[Check all 16,720 starts](spine_check.py) on the ten integer cuboids of that area, or generate a disk for the 1 × 4 × 41 and 1 × 9 × 20 boxes.

```sh
python3 -B walk.py certificates/diagonal-105-seeds.json --pieces 15 --minimum 7
python3 -B spine_check.py
out=$(mktemp -d)
python3 -B spine.py 105 5 21 > "$out/pair.json"
python3 -B verify.py "$out/pair.json" --minimum 2
```

## Reproduce the evidence

```sh
python3 -B replay.py --extended
sh formal/check.sh
```

The first command uses Python and a C++17 compiler to regenerate certificates, repeat searches and test damaged inputs. The second uses Lean 4.19.0 and its standard library.

- [Generate the sheet](sheet.py) from [52 letters](certificates/six-6802.json). Compare [signed residues](verify.py), [physical vertices](physical.py) and [edge propagation](walk.py).
- [Exhaust all 1,251,568 starts](allboxes.cpp), [inspect the six boundary pairings](certificates/six-6802-tours.json) or [build a family of six-box disks](staircase.py).
- [Recompute the 198 path cases](path_check.py) by moving across physical box edges. Compare every [row](certificates/path-census.txt) with the [refined-grid calculation](path_census.cpp).
- [Read the axis constraints](formal/Offsets.lean) and [check the smallest area for seven targets](offsets.py) with one fixed placement in thin charts and unrestricted pieces. The general generator uses separate squares. The [34-cell example](certificates/offsets-34.json) attains two different offsets on a common quotient.
- [Test a false lead for seven](row_obstruction.py). All seven lattice matchings work, but the sides reverse order in five rows. [Lean checks](formal/RowExample.lean) the matchings and proves that integer affine corrections and integer-valued corrections with periods three and five cannot restore the required widths.
- Read the Lean proofs for [the six surface maps](formal/SixPanels.lean), [two strips](formal/TwoPanels.lean), [two paths](formal/PathPanels.lean) and the [two-target limit under the strip matching rule](formal/Spine.lean). The uniform theorem `Nets.Grid.negative_answer` uses directed edge coverage. The [sharper recurrence](formal/ProbeCost.lean) is a separate calculation.

The continuous geometry, planar topology arguments and geometric reductions behind the finite checks are outside the formal proofs.
