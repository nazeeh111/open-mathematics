# Formal coverage

Use Lean 4.36.0 and its standard library. The files prove parts of the argument. They introduce no new axiom and use no admission. The general graph theorems are proved in the paper, with only partial formal coverage.

* [Witness](Witness.lean) checks the local alternating product and the polar form of support parity. It proves the expansion of a first-list generator into second-list generators, and the extension of the parity identity by linearity. The hypotheses supply the independence and local membership properties.
* [Nested](Nested.lean) works with a binary linear span defined inductively. From spanning and consistency data it proves vanishing on the two required subspaces. The data include the ability to adjust any vector in the direct sum into the smaller space by the chosen generators on the opposite side. The lift extends the vanishing result to include the prescribed vertices.
* [Incidence](Incidence.lean) uses the preceding result on a four-slot graph. With the specified restriction, lifting data and support-parity factorization it obtains a partition into simple cycles whose actual edge counts are even. It also treats a general additive weight. The proof imports the earlier incidence, decomposition and parity arguments from [the graph files](../../lean/) and [the split files](../../splits/lean/).
* [Charge](Charge.lean) checks the two end-code dimensions and the local projection-rank identities. It proves component inequalities and the reservation estimate, including a port with visits. It gives the bounds on ranks, cross-edge charges and numbers of centres, from the indicated structural hypotheses. The numerical charges use units of one sixteenth and some input margins are doubled.
* [Accounting](Accounting.lean) combines the rank counts with the formula for the deficit, the visits and the losses. It sums the reservations and proves the two packing thresholds. The field `kernels` counts the total loss of constant dimensions across the two lifts.
* [Square](Square.lean) shows in the square case that the degree budget forces two sets taking four edges apiece and that equality forces two internal visits. It proves the elimination of the three conditions as a Boolean identity from the transfer and deletion hypotheses, as well as preservation of minimality, cancellation, the order parity test for coinciding contacts in the square case and the contradiction for the ranks.
* [EvenGirth](EvenGirth.lean) proves the numerical consequences of the spanning list, the equality for longer cycles and constraints on the numbers of charged components. It gives the bound for the revised centre order, the six-cycle cases and the contradiction from the final cut and deficit parity. It also verifies the last inequality for the stronger rank criterion and the shortcut and component bounds used for a shortest even cycle.
* [Signed](Signed.lean) proves the opposite-bit implication at a single visit and the resulting bounds on the local weight. It covers the numerical parts of the full-group restriction, the small-shore argument and the transfer of weights.

The matching theorem, construction of the groups, independent representatives, derivations of the incidence and dimension hypotheses, graph structure underlying the charges and the choice and expansion of the cycle at large girth remain outside this formal verification.

## Reproduction

Run in this directory in the repository or in `anc/boundary/lean` in the archive.

```sh
sh verify.sh
```

This writes to a new build directory. It compiles 15 modules, including the five imported modules and the two audits [Inspect](Inspect.lean) and [GirthAudit](GirthAudit.lean), with warnings treated as errors. It prints the axioms of the 81 named results and runs Lean's `leanchecker` on each module.

For an independent kernel, place compatible versions of `leanexport` and `nanoda_bin` on the path. Substitute the build directory printed by the first command for BUILD.

```sh
python3 -B recheck.py BUILD
```

The reader checks that the names agree with both audits and requests those declarations and dependencies from the exporter. Only the standard principles `propext`, `Classical.choice` and `Quot.sound` are permitted. To resume, append the names of the remaining modules, for example `Signed Incidence`.
