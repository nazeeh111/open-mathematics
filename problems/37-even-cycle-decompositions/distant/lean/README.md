# Formal coverage

The sources use Lean 4.36.0 and its bundled library. The directory containing this file is `lean/`. In an extracted source package it is `anc/distant/lean/`, with [Linear.lean](../../lean/Linear.lean) and [Cycles.lean](../../lean/Cycles.lean) supplied separately in `anc/lean/`. Run from the parent of this directory with the pinned toolchain on the command path.

```sh
sh lean/verify.sh
```

This builds in a fresh folder, treats warnings as errors and runs `leanchecker` over twelve modules. [DCheck.lean](DCheck.lean) prints the dependencies of 44 declarations. For a separate kernel, put compatible versions of `leanexport` and `nanoda_bin` on the command path and use the folder printed by the build.

```sh
python3 -B lean/recheck.py .build/lean.XXXXXXXX
```

The checker exports the named roots and dependencies, rejects unlisted axioms and requires a successful check reporting each requested name. The only permitted standard axioms are `propext`, `Classical.choice` and `Quot.sound`. There are no admitted lemmas, new axioms or native computation shortcuts.

## From a kernel test to a cycle partition

[Kernel.lean](Kernel.lean) works in an arbitrary finite edge list with four slots at each vertex. Each edge has two distinct ends and slots at a vertex are distinct. Given a list of sites without repetitions, surjectivity of its local maps on even edge sets, and a linear signing vanishing on the joint kernel, `kernelSpan` constructs the representation by alternating products one site at a time. The theorem `kernelCycles` uses the earlier formal results on two layers and support-minimal even sets to obtain a disjoint partition of the entire edge set into nonempty connected simple cycles of weight zero.

## Groups in the rank estimate

* [Columns.lean](Columns.lean) proves that the columns of a binary self-orthogonal array of even length at most six can be paired by equality as a permutation of a list of doubled columns. The type of rows is arbitrary.
* [SixFour.lean](SixFour.lean) proves existence of an equal pair among six columns in the mixed case. The two coordinates of the key come from the singleton. The hypotheses give additivity, surjectivity of the key and cancellation of its alternating form by the six-column dot product. If no columns coincide, all kernel rows are constant there, so values at two preimages of the standard basis would distinguish all six columns.
* [Part.lean](Part.lean) uses sixteenths as integer units for the component and group bounds. It starts with the incidence inequalities, small-case restrictions and bounds on unpaired ends. `groupBound` covers groups of arbitrary size, and counts the vertices in components of order two or three when the small components are trees.
* [Account.lean](Account.lean) proves the individual centre payments and combines them with the dimension and incidence estimates. Its input structure `Data` supplies the dimension inequality with closed-trail costs discarded, the summed expectation inequality and the incidence inequality. The result `estimate` has the stated coefficients after scaling by 800. The near-equality consequences include the bounds on counted incidences, visits on cross edges and the total size of small nonsingleton components.

## Cycle selection and suppression

* [Balls.lean](Balls.lean) proves the diameter and length comparisons, expansion from the edge count, induction over arbitrary radii and the exclusion of the large-attachment alternative. `sizeBound` uses the large-set logarithmic inequality on powers of two and the small-set inequality after rounding. `smallCut` takes the stated Moore, shortest-path, tree, shortcut and ball hypotheses, then bounds the order and excludes outside edges in the attachment case.
* [Trim.lean](Trim.lean) defines the outside-incidence sum on vertex lists and directed incidence lists. Each undirected edge is represented by both arcs. Suppressed vertices may remain as isolates. `retain` and `other` prove both directions of the comparison when the retained set is isolated inside its shore and misses the removed incidences. `packing` combines the comparisons across a list, and two disjointness implications handle the possible changes of shores.
* [Region.lean](Region.lean) proves the trimming and mark counts, the size limit from a cycle detecting a discrepancy, and the final contradiction for every region order in the numerical range. `noFailure` takes the component and boundary counts in the paper, including the coverage of the region by visits and the incidence bound at its clean singleton vertices.

## The two-tree construction

[Pivot.lean](Pivot.lean) proves the column selection step over an arbitrary family of local types. A surjective starting evaluation map can be changed one column at a time to use the given additive generators. At each replacement a preimage of the relevant coordinate unit vector permits a correction without changing the other coordinates. This proves the same selection as the determinant argument in the paper. The file also proves simultaneous correction of the pivot evaluations and the site-count identity.

## Limits

These results do not formalize the complete graph theorems. In particular the linear matroid matching and matroid union theorems, the Moore bound, the graph-to-rank construction, the random ordering argument, the geometric construction and lifting of cycles, the extraction of the numeric data and the applications to infinite families use the mathematical proofs in the paper. The finite Python checks are separate.
