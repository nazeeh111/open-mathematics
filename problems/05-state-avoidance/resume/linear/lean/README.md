# Lean check for the one-cluster phase argument

Run the replay with Lean 4.19.0, the version pinned by the entry's existing Lean project. Set the environment variable below if Lean is outside the executable search path.

    LEAN_BIN=/path/to/lean sh replay.sh

The replay rebuilds the existing `StateAvoidance` module and checks `PhaseLift.lean` with Std. It audits each theorem's axioms. Lean 4.19.0 reports only `propext`, `Classical.choice` and `Quot.sound`.

- `existsPhase` constructs the phase map by matching images after the cycle entry depth, proves that it is the identity on cycle indices, and proves that the chosen letter rotates it.
- `omittedPhaseOfCollision` proves that a collision in a function from `Fin m` to `Fin m` forces a missing phase.
- `liftOmittedPhase` proves that the entry prefix and the rotation suffix move a missing phase to an avoidance word for a specified cycle state.
- `shortWitnessFromRankGrowth` proves the stopping bound for an abstract rank filtration with monotonicity, stabilization, and dimension bounds.
- `avoidCycleOfPhaseRank` derives an eventual collision from a reset word, applies the stopping bound, and gives an avoiding word of length at most $2n-2$ for cycle size at least two.

The checked implication takes the filtration ranks and their hypotheses as inputs. Establishing these inputs from centered phase columns, proving the cycle-entry assumptions from a functional graph, and handling targets outside the cycle or a one-state cycle remain in the [mathematical proof](../../cycles/README.md).
