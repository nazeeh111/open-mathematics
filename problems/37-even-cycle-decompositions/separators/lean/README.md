# Lean verification

Run the following command from the directory containing `checks/` and `lean/`. In the unpacked article this is `anc/separators/`. Use Lean 4.36.0 with `lean` and `leanchecker` on the path. Only Lean's bundled libraries are needed.

```sh
sh lean/verify.sh
```

Each run compiles into a fresh subdirectory of `.build/`, treats warnings as errors, prints axiom dependencies and asks `leanchecker` to replay each module. The input files `Linear.lean`, `Cycles.lean` and `Duality.lean` come from the earlier paper in `../lean/` and are included in the archive. There is no external package resolution.

For an additional check, add `leanexport` and `nanoda_bin` from the same toolchain to the path. Pass the fresh output directory printed by the previous command to [recheck.py](recheck.py). It exports the audited claims with their dependencies and requires Nanoda to check the exported declarations with no undeclared axioms.

```sh
python3 -B lean/recheck.py .build/replay.XXXXXXXX
```

## The integer criterion

[Cumulant.lean](Cumulant.lean) defines the coefficient by recursion on the size of the edge set, starting with a chosen edge. The proof works with integer sums in the kernel. [Enumerate.lean](Enumerate.lean) constructs a complete duplicate-free list of edge subsets. The two cancellation arguments in `Quartic.Cumulants.obstruction` imply the following results.

* `Quartic.Cumulants.strong` gives a partition into balanced simple cycles for every binary signing of even total when the coefficient is nonzero.
* `Quartic.Cumulants.ordinary` gives an even-cycle decomposition when the coefficient is nonzero and the edge count is even.

Both statements require a quartic incidence system defining a loopless graph, an exact edge list and a distinguished edge. Independence of the edge choice, the polynomial description and the formula for wreath graphs are proved in the article.

## The chromatic criterion

The final statement is [Quartic.Counting.fourColours](Enumerate.lean). It has the following hypotheses.

* The edge and vertex lists contain each object exactly once. The graph has four distinct incident edges at each vertex, and each edge has two distinct ends. Parallel edges are allowed as distinct objects.
* There is an edge, and the edge list has even length.
* Nine does not divide the ordinary count of proper vertex colourings with four labelled colours.

The conclusion is a disjoint edge partition of the full edge set into connected nonempty subgraphs of degrees zero and two, each of even length. See `System.Cycle`, `System.CyclePartition` in `../lean/Cycles.lean` and `parityLength` in [Cuts.lean](Cuts.lean). Connectedness is expressed in terms of edge adjacency. These cycles cannot visit a vertex twice. There is no bound on the number of cycles.

| Module | Main step |
| --- | --- |
| [Cuts](Cuts.lean) | Derive two binary flows by duality from a pair of cuts satisfying the parity test. Assemble the three layers and split them into simple cycles. |
| [Folds](Folds.lean) | Prove the finite integer sum identities, including reindexing and cancellation. |
| [Labels](Labels.lean) | Count ordered cut pairs vanishing on a mask modulo three by cyclic rotation. |
| [Sieve](Sieve.lean) | Pair off masks of opposite parity when the graph has no decomposition. Sieve the proper labels. |
| [Complement](Complement.lean) | Factor the count on complementary masks. Prove the divisibility condition for pairs of cuts. |
| [Gradients](Gradients.lean) | Identify binary cuts with differences of vertex bits and evaluate a difference at the two ends of an edge. |
| [Chromatic](Chromatic.lean) | Pass to ordinary vertex colourings, proving that every fibre of the map onto cut pairs has the same size. |
| [Enumerate](Enumerate.lean) | Construct duplicate-free lists from the graph listings and eliminate the auxiliary enumeration premises. |

This is the direct counting proof in the final section. The realisation of complete listings is a mathematical construction. The proof does not run an exponential enumeration on the inputs to the order theorem.

## Joining at a triple

* [Splice](Splice.lean) and [Join](Join.lean) prove that the specified paths on opposite sides join into simple balanced cycles and that the disjoint unions cover the prescribed edge sets. The proof uses the boundary and routing hypotheses. The necessity direction of the exact rule is in the text.
* [Transfer](Transfer.lean) proves propagation for abstract profiles, including the exceptional order-five calculation and assembly when the profiles are realized.
* [Five](Five.lean) verifies the small words used at an order-five node.

## Four-port series joins

[Series.lean](Series.lean) proves the change-of-weights rule for abstract profiles and the signed series implication `FourPorts.series`. A good cap at either input yields coherence and flexibility at the output. Both through pairings are good, and the cap is good when both input caps are. The assumptions list what actual concatenation and disjointness give. The graph proof of these assumptions and the argument with separating vertices are in the paper.

## Routing through an odd cycle with attached trees

[Branches](Branches.lean) proves the local recurrence and the existence of branch realizations for either parent layer, by induction on arbitrary trees. [BranchTable](BranchTable.lean) gives finite witness relations. [Unicyclic](Unicyclic.lean) checks all their transitions with kernel reduction, proves they suffice for arbitrary lists and closes the walk at a normalized split. [Return](Return.lean) removes the normalization and starting point restrictions.

The statement <code>Branches.returnCycle</code> is for a unit-weight cycle given as a list of pairs of branches. It requires an odd number of positions and a positive even number of split positions. It produces a closed sequence of layers and bits, with realizations in all the branches. The graph reduction to this problem, switching, the spanning-tree steps in the exterior, and the two conclusions about blocks and bonds are in the text.

## Limitations

[Audit](Audit.lean) instantiates the statements and reports their axioms. The proofs use no admissions or new axioms. Depending on the declaration, the reported dependencies are drawn from the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`.

The structural splitting, graph-level substitution at overlapping separators, catalogues, rank inequalities, order bound, polynomial identities, rotation classes, signed subdivision extension and construction on cubic graphs are outside this Lean development.
