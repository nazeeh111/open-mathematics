# Lean verification

Run these commands in this directory with Lean 4.19.0 and Lake. The compiled
cache is optional and avoids building the Mathlib imports locally.

```sh
lake exe cache get Mathlib.Algebra.Order.Floor.Ring Mathlib.Data.Real.Archimedean
lake build
```

On macOS versions where the bundled linker produces a cache executable that
fails to launch with a `__DATA_CONST` error, run the cache tool through Lean:

```sh
lake build +Cache.Main
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get Mathlib.Algebra.Order.Floor.Ring Mathlib.Data.Real.Archimedean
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
inequalities. The geometric derivation of this predicate is outside these
files.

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
