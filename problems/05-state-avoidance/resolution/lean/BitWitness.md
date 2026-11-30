# Affine bit witnesses

`BitWitness.control` assigns arbitrary high bits to four affine reads with coefficients 1, 2, 4, and 8. Each read uses the residue modulo 16 and has an independent offset. The proof chooses a witness in any interval of 16 consecutive natural numbers. First it either adds one or leaves the starting point alone to set the coefficient-eight read. It then uses optional increments of two, four, and eight to set the remaining reads. Each increment toggles its designated high bit and leaves every previously set read unchanged.

`BitWitness.earlierHighFinalLowMod512` specializes the result to up to four queried positions of the automaton. Earlier bits are high so the trajectory remains in the outer cycle. The last bit is low so the active gate maps the trajectory to the target. Reducing the positions modulo 512 preserves their residues modulo 16.

The arithmetic audit reports only Lean's standard `propext` axiom for the main bit theorems. `BitWitnessCosts.lean` separately checks the 43,531 lower bound for a schedule with at least five expensive blocks and the initial gate. Its theorem has no axiom dependencies.

From this directory, with Lean 4.19.0 on the path, run

```sh
scratch_dir=$(mktemp -d)
lean -o "$scratch_dir/BitWitness.olean" BitWitness.lean
LEAN_PATH="$scratch_dir" lean BitWitnessAcceptance.lean
lean BitWitnessCosts.lean
```
