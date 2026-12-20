# Partial Lean 4 proof

Use Lean 4.36.0 with its standard library. From this directory run

```sh
sh verify.sh
```

The script prints the output directory. Compilation uses one thread and treats warnings as errors. It includes the shared files `Linear.lean`, `Cycles.lean` and `Duality.lean` under `../../lean/`. In the source archive these are under `anc/lean/`. It checks the 48 named results in `Inspect.lean` and replays the compiled files with `leanchecker`.

If `leanexport` and the independent Nanoda checker `nanoda_bin` are installed, pass the printed directory to the second checker. The exports include dependencies.

```sh
python3 -B recheck.py /path/to/output
```

A module name or several names after the path restrict this step to those exports. The configuration permits only the standard principles `propext`, `Classical.choice` and `Quot.sound`. Temporary export streams are removed after acceptance. The files use neither admissions nor new axioms.

## Coverage

* `Root.lean` works with actual edge subsets in a finite four-slot incidence graph. It proves that a nonzero turn forces degree two in both layers. If the weight on even edge sets avoiding the root is represented by pairing with one layer on a list of sites, both layers partition into simple cycles, all balanced away from the root. The adjusted weight is zero on sets touching the root and agrees with the input weight on sets avoiding it.
* `Radical.lean` proves the sufficient direction of the radical test, using binary elimination in the shared theorem `Quartic.annihilator`. The tests can be any list of distinct even edge sets off the root for which the radical condition holds. For the full radical, list the whole finite space once. The theorem `Quartic.System.prescribed` takes the test condition, a graph, an additive weight on the restricted space and an initial even edge set realizing the pairing. It returns an even edge set with the same pairing, the two root degrees, and simple cycle partitions of the layers and of the whole edge set.
* `Mixed.lean` gives the passage from a consistent, spanning selection of the two types of equations to the radical condition. It assumes the local generation and separation properties derived in the text. It also proves parity and uniqueness implications in the one-group case.
* `Offers.lean` proves the binary port criterion and implications used in gluing, including the case when both sides miss a pairing. It uses abstract sets of path weights and the set of disjoint pairings.
* `Shore.lean` proves the two possible site counts, transfer of spanning under projection, agreement of linear forms from generators and the resulting plane parity. It also checks inequalities for paying components, the parity arithmetic of the two-copy construction, the order consequence and the matching deficit calculation.

The matching theorem, the general derivation of the selection hypotheses, the complete graph cut count, the geometric constructions and the general realization of paths in the splice arguments use the proofs in the paper. The development does not claim a formal proof of the full paper or of Markström's question.
