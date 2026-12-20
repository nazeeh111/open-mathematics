# Lean 4 coverage

The development uses Lean 4.36.0 with Std. It has no mathlib dependency. It proves the following conditional graph and algebra statements at arbitrary finite size.

* [Exchange](Exchange.lean) proves that a list of scalar equations can be chosen consistently and with spanning first entries, given separate choices for the two goals. The dual is represented by a type of functionals. Spanning means that the only element vanishing at the chosen columns is zero. The proof replaces one pair at a time by a pair in the spanning list and corrects the functional using a homogeneous direction. The termination measure is the length of the list containing all indices of disagreement.
* [Capacity](Capacity.lean) proves the aggregate equality forcing each group to contain either the lower or upper quota, and that every nonfull group is short by exactly one dimension and selected at the upper quota. The dimension inequalities and optimality equations are hypotheses.
* [Split](Split.lean) turns vanishing on each of the two supported spaces into two disjoint representations by eliminating the two coordinate families. It then applies the shared graph duality proof to obtain two even-degree layers on which every even edge set has zero weight and an edge partition into simple cycles.
* [Ordinary](Ordinary.lean) counts incidences at both ends of each edge, derives the handshake identity, proves that edge parity is the parity of the nonzero local coordinates, and obtains a partition of all edges into even cycles from the support split. The edge and vertex lists contain each object once.
* [Lift](Lift.lean) proves the final application of the two-copy condition. The theorem `chooseAndLift` combines a feasible parity assignment and separate spanning choices with the exchange theorem to obtain a cycle partition. Its hypothesis `GroupData` encodes the structural input for each legal selection. The evaluations of a one-sided vector on the other side vanish, the additional relations from the even-sized groups hold, and a vector satisfying all the relations has an expansion with the indicated weight and zero projected sum. These properties are derived mathematically in the manuscript. They are explicit inputs to this formal theorem.
* [Regions](Regions.lean) checks the component and group inequalities and the numerical charges from the projections, inequalities on incidences and orders of centres. The visits on a component increase by two when a four-edge shore is chosen there.
* [Totals](Totals.lean) sums the group bounds, substitutes the quotient, lifting, visit and rank relations and derives the weighted threshold of six. The record `Bounds` gives the exact inputs. The restricted Gram ranks and outside surpluses there are twice the corresponding half-integer quantities.

The formal coverage is partial. In particular the linear matroid matching theorem, construction of the groups, derivation of their projected spaces and realization data, graph structure behind the component and rank inputs, and the examples are outside the Lean proofs. The unrestricted question has no asserted proof here.

The shared modules [Linear](../../lean/Linear.lean), [Cycles](../../lean/Cycles.lean) and [Duality](../../lean/Duality.lean) use a finite four-slot incidence system. A graph has four distinct edges at each vertex, each edge with exactly two distinct ends. A simple cycle is a nonempty connected edge set with degree zero or two at every vertex. A cycle partition uses disjoint joins of such edge sets ending in the full edge set.

## Rebuild and replay

Run from the directory containing this README, in the repository or under `anc/splits/lean` in the source package.

```sh
sh verify.sh
```

The script makes a new object directory, compiles all eleven modules with warnings as errors, prints the assumptions of the 38 selected theorems, and runs `leanchecker` for every module. To verify the exports separately, install a compatible `leanexport` and `nanoda_bin` in the executable search path. Replace BUILD with the object directory printed after the version.

```sh
python3 -B recheck.py BUILD
```

This second step checks the listed theorems and their dependencies with Nanoda. It permits only the standard principles `propext`, `Classical.choice`, and `Quot.sound`. A module name or names can follow the build path to resume a partial check. The script requires the target lists to agree with [Inspect](Inspect.lean).
