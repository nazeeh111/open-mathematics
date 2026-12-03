# Ideals with forced coordinates

Let J be the finite poset of ideal coordinates and let M contain the thresholds of all required marks. Their downward closure A consists of the coordinates lying below at least one member of M. An ideal contains every threshold exactly when it contains A.

Lean verifies an order isomorphism from the interval of ideals containing A to the ideals of the induced poset J∖A. The forward map restricts membership to the remaining coordinates. The inverse restores A. Thus for q original coordinates the residual representation has exactly q−|A| coordinates. In a finite ideal lattice this is also the length of a longest chain, counting strict steps: each inclusion adds at least one element, and a linear extension gives a chain adding one element at a time.

The Lean declarations prove the threshold equivalence, the order isomorphism, and the residual cardinality. Identifying the application’s marks with these thresholds and obtaining its original ideal representation are separate inputs.

Run `lake env lean ForcedCut.lean` with the pinned Lean 4.19.0 dependencies. All three axiom audits reported only `propext`, `Classical.choice` and `Quot.sound`.
