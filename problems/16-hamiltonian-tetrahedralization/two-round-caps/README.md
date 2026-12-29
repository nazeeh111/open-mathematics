# Two rounds of flips on capped three-polytopes

[LaTeX](../two-round-caps.tex) · [PDF](../two-round-caps.pdf) · [arXiv package](../two-round-caps-arxiv.tar.gz) · [Reader’s guide](../guide.md)

The [paper](../two-round-caps.pdf) proves a two-round construction after replacing the faces of an arbitrary triangulated sphere by specified triangular disks. Its 41-triangle disk works at every vertex of every convex realization. These files check the finite data in the proof and exercise the geometric construction on exact examples.

Run in this directory with Python 3.10 or later. Both programs use only the standard library. Keep assertions enabled.

~~~~sh
python3 -B check.py
python3 -B geometry.py
~~~~

## Finite parts of the proof

The first program constructs the 42-triangle sphere, restores the opening and compares triples to form the dual. It checks the sphere by its links, incidences, connectivity and Euler characteristic. It searches for the requested paths and cycles, then independently checks that each returned order covers the correct set and uses the right contacts. To print the orders, use the first option below. The second checks that the two triangle tables and the two long paths in the LaTeX source agree with the program. It requires the source in the parent directory.

~~~~sh
python3 -B check.py --show
python3 -B check.py --paper
~~~~

All three ordinary orders, three paths with an omitted owner, eight cycles with specified omitted owners and three cycles at old rim vertices must exist. Each of the twenty interior vertices permits at least one closing pair. The counts by pair in the order (1,2), (1,5), (2,5) are 11, 13 and 9.

The matching recursion for the 38-node graph checks all 413 complements. The numbers with two, three and four components are 100, 209 and 104. There are no single cycles. The graph comes from the first record of [McKay's nonham38m4.pc](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), dualized, relabeled and opened as in the paper *Joining contours by color changes in Hamiltonian tetrahedralizations*. The triples in this package are sufficient. No download is required.

## Checks illustrating the construction

The first program also constructs the combinatorial spheres at the first three sizes of the sharp family. They have 7,054, 12,343 and 17,632 vertices. It checks the old path systems for every stated target at these sizes, the fixed turn at the chosen label and the separation of the copies.

The second program builds rational spatial examples directly. The degrees, paths and flip tests are exact. It projects from a vertex, places the rim on a parabola, solves positive weighted averaging equations in rational arithmetic and integrates the support-plane differences. It verifies the supports of the actual three-dimensional points. For each move it checks strict piercing by the signs of the five minors, the boundary faces and the exact local volume identity. It checks every consecutive triangular contact and equality of the ordered cell set with the output mesh.

- The 65-vertex hull is tested once per omitted old triangle. Each pair of flips produces a 125-cell marked traversal.
- The 84-vertex hull has three simultaneous attachments to a single triangle with all three port owners omitted. Two rounds produce a 158-cell cycle.
- The 289-vertex hull has an omitted region that splits into a line of three triangular pieces. All six intervals are tested for an exit. Nine insertions, including six pieces along the rim, produce a 568-cell cycle.

These examples supplement the proofs. They do not decide existence for arbitrary convex three-polytopes.
