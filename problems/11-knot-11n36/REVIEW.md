# Independent review and acceptance

A fresh-context Codex GPT-6.1 Sol reviewer inspected the following
[Stack+ review packets](reviews/) from the repository root. The ZIPs preserve the files as presented for review.

| Packet | Review scope |
|---|---|
| `988aee926979721584659ad62b6c45b1bf66e1aaf846c63275f7675d29a221b9` | Locally flat argument, knot Floer calculation, diagram replay and Lean Alexander minor. |
| `d1ffb87d47423fe91822d3539c5c9f4d27c2f49cefa10607c2ac5daa882e3532` | Updated topological certificate, two-band upper bound, mutant filling and all-framings test. |

The first review reproduced both Python checks and compiled the Lean
Alexander module. It flagged the initial Freedman reference and the lack
of a combinatorial certificate for the Conway identification. The
reference was replaced and Regina's search now reaches the Conway diagram
by Reidemeister moves up to reflection.

The second review reconstructed the rational-tangle framing proof, repeated
all 9,432 family checks, and verified the opposite component parity,
planarity and a third determinant sample at every family. It confirmed the
419 Jones exclusions and the orientations used in the rank-one filling.
It also replayed the two-band reduction to the unknot.

Subsequent review of the surgery restriction identified the two possible
lifts of the finite-field Alexander coefficients. Torsion alone permits
both genus 24 and genus 34. The final argument distinguishes them by the
Casson–Walker invariant. The sign in the Jones derivative was checked
against a positive trefoil control. The acceptance script compares the
entire spectrum of a fresh branched-cover triangulation as well as the
two pinned samples. The construction, restricted integer-surgery test and
classification of the 54 selected Rasmussen inputs have different scopes.
All leave the smooth nonorientable four-genus unresolved.

A final review also checked the homological divisibility restriction on
all single-band targets and the exclusion of satellite, composite and
torus knots as possible integral surgery sources. Both restrictions
apply under the corresponding band hypotheses. They leave the general
smooth embedding question open.

A fresh review replayed the 19-crossing target's exact complement
certificate and independently enumerated the ten level diagram signatures.
It checked the linking-number framing parameter, the twisted-homology
obstruction to disjoint disks, and the order-two branched-cover
construction. The smooth Floer obstruction for the exceptional link
also has explicit covering-knot triangulation paths.

Independent replay also verified the two branch components as unknots,
the primitive fillings, the exact 37/29-move covering-knot identification
and the nonzero Floer invariant. After compiling the Lean generator-table
dependency, the reviewer reproduced the zero and one filtration-image
dimensions. This eliminates the exceptional all-unknot first-band record
in the smooth category.
