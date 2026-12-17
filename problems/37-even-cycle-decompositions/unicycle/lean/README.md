# Formal coverage

This is a Lean 4.36.0 development using only the bundled library. Use the directory containing both `checks/` and `lean/`. In the source archive this is `anc/unicycle/`.

```sh
sh lean/verify.sh
```

The script builds each module with warnings treated as errors, lists axiom dependencies for the public claims and invokes `leanchecker` on every module. The shared files `BranchTable.lean` and `Branches.lean` are included at `../separators/lean/`. To check the exports with the bundled Nanoda checker as well, use the fresh output directory printed by the script.

```sh
python3 -B lean/recheck.py .build/lean.XXXXXXXX
```

## Interpretation

A branch is a finite ternary tree with a parent edge at each internal node. A tip supplies its two bits conditional on the layer. The two alternatives may have different realizations. `Fits` specifies existence by the degree and bit equations throughout a branch. For a list of pairs of branches, `Walk` requires the cycle equations at each position and branch realizations for the two layers actually selected. Every step crosses one cycle edge of weight one.

[Flags.lean](Flags.lean) proves `firstBit` for trees of arbitrary size. It shows that, unless a flag change is possible, the first coordinate equals the sum of the initial values and the edge weights, plus the parity of the internal vertices with two marked incidences.

[Switch.lean](Switch.lean) checks finite implications by kernel reduction. A state has two bits, its layer and the bit at the arrival vertex. Away from the chosen positions one can move through an unsplit position by adding two fixed bits. The precise addition is given by `plain`. Two exceptional positions close the walk through arbitrary intervening additions when both split, one splits and one has equal inputs, or both have equal inputs with different flags.

[Travel.lean](Travel.lean) composes these local implications for lists of arbitrary length. The two main conclusions are instantiated in [UCheck.lean](UCheck.lean).

* `Branches.oddShore` starts at a split position with all other positions unsplit. At one further position the two initial first coordinates differ under zero shore bits, and the marked count is odd. A closed walk exists.
* `Branches.pairedShore` starts at the paired position chosen in the proof. All positions are unsplit, with different initial first coordinates. The first marked count is odd. The remaining number of positions is even and the sum of their forms is one. A closed walk exists.

Here `baseBit` uses only the first coordinate at the tips. In the graph construction that coordinate does not change with the selected shore. `Mark` counts the marked degree-two vertices off the cycle modulo two. For equal flags, `form` is this count plus the common flag, which is the contribution of the root. The proof for a homogeneous set of equal positions uses the quantity `Cost` to combine the parity calculations.

## Limits

The Lean claims start from the branch and cycle data. The construction of those data from graph edges, the initial reduction, choice of a bond, identification of the linear forms, nonvanishing by suppression, exterior completion and final graph theorem are proved in the paper. The Lean files use no admissions or extra axioms. The export checker accepts only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
