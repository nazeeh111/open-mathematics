# Two triangular faces among the degree-four chain patches

Suppose P is a four-connected simplicial convex 3-polytope. Exactly two of its facets contain only vertices of degree greater than four. If at most twelve vertices have degree greater than four, the **boundary dual has a Hamiltonian cycle**. The chain lengths and total number of vertices are unrestricted. A Hamiltonian cycle in the boundary dual gives a vertex-only Hamiltonian tetrahedralization by the [facet-cycle lemma](../facet-path.md).

Use the [degree-four chain decomposition](chains.md). Its simple plane graph H on the h higher-degree vertices has two triangular faces and q=h−3 quadrilaterals. All face boundaries are simple cycles, so H is two-connected: a cut vertex would occur twice on a face walk. Write s,t for the triangles in the dual map. The two-row ladder filling each quadrilateral has at least two columns. With four contacts it supports both noncrossing pairings. With two contacts its spanning path can realize four of the six port pairs, independently of the other patches. Indeed, for two ports at the same end, traverse both rows and cross at the opposite end. For one port at each end, crossing each column's rung works when the starting and ending layers differ by the parity of the number of columns. These four possible pairs leave two complementary forbidden pairs. Disallowing the forbidden pairs for the **omitted** contacts gives the same test, since the two retained contacts complement the omitted ones.

Choose a simple dual path from s to t. At each traversed quadrilateral require its entering and leaving sides to be an allowed omitted pair. Also require the set of primal edges crossed by the path to form a forest. Remove the path's edges from the dual. The remainder is connected: otherwise some nonempty dual bond in the deleted set would give a cycle in the primal forest. Its triangle nodes and its traversed quadrilaterals now have degree two. Each other quadrilateral has four contacts. Apply its two noncrossing pairings and merge any two distinct circuits meeting at such a node by changing its pairing. Connectivity ensures that as long as several circuits remain there is a meeting of this kind. The resulting single circuit lifts to a Hamiltonian boundary cycle by the local ladder constructions. Conversely a Hamiltonian boundary cycle gives such a path. Each triangle omits one edge. Each quadrilateral uses two or four contacts: their number must be even and cannot be zero, since other triangles exist. With two contacts its restriction is a spanning path of the ladder. The ladder is bipartite with equally many vertices of either color, so its ends must have opposite colors. This excludes precisely the two pairs forbidden above. The omitted edges therefore consist of one simple path between s and t and possibly disjoint cycles. Restoring the edges of those omitted cycles preserves connectivity of the retained dual, already witnessed by the Hamiltonian traversal. The remaining omission path still obeys the local rules, and connectivity of its complement is equivalent by plane duality to the crossed primal edges forming a forest. Thus the simple path test is exact at every size. Failure would rule out a boundary cycle, while the [two-triangle pulling theorem](triangle-cover.md) would still give Hamiltonian tetrahedralizations.

There is always a path obeying the local pair rules if the forest condition is dropped. Split every quad node into two cubic nodes joined by a new edge, putting the two ports of each forbidden pair at the same node. The expanded multigraph is bridgeless: deleting any old edge preserves connectivity after contracting the new edges, and deleting any new edge leaves its two nodes connected via the complement of their original face, a connected disk of faces. By Petersen's perfect matching theorem choose a perfect matching. The new edges alone form another matching leaving just s and t exposed. The symmetric difference contains an alternating s–t path. Contracting its new edges yields a simple path because each visited split pair is used in its entirety, and because the two old edges used there attach on opposite sides of the split, the local rule is satisfied. This construction isolates the remaining forest condition.

For the finite check, Euler's formula gives exactly 2h−3 edges. Conversely a two-connected simple plane graph with this edge count and all face sizes at most four has exactly two triangles, since its faces have size at least three. The [checker](two-triangles.cpp) enumerates all simple dual paths whose crossed edges pass the forest test, merging two disjoint components whenever it appends an edge. Number the four sides of each quadrilateral from 0 through 3 in boundary order. A forbidden matching has label 1, 2 or 3 given by bitwise exclusive-or of either paired pair of side numbers. Thus for each visited quadrilateral the path is blocked by precisely one choice, the label of its own entry and exit. Search for a decoration blocking every recorded path. For an as-yet-unblocked path, at least one of its unassigned blocking labels must be chosen. Branch over each such choice. A path with no possible remaining blocker certifies its current branch. If all paths have already been blocked, report the counterexample to the certificate test. All branches passed on every graph in the table.

| h | Maps | Decorations per map |
|---:|---:|---:|
| 4 | 1 | 3 |
| 5 | 3 | 9 |
| 6 | 9 | 27 |
| 7 | 35 | 81 |
| 8 | 146 | 243 |
| 9 | 731 | 729 |
| 10 | 3,807 | 2,187 |
| 11 | 21,194 | 6,561 |
| 12 | 120,857 | 19,683 |

From the problem folder, use [plantri 5.8](https://users.cecs.anu.edu.au/~bdm/plantri/) and a C++20 compiler.

~~~sh
set -o pipefail
c++ -std=c++20 -O3 degree4/two-triangles.cpp -o /tmp/two-triangles
for h in 4 5 6 7 8 9 10 11 12; do
  plantri -pc2f4e$((2*h-3))a "$h" | /tmp/two-triangles || exit 1
done
~~~

Completeness at the listed sizes relies on plantri's enumeration of embedded simple graphs with connectivity at least two. The proof is outside Lean. Nazeeh Abdul-Hadi selected the unrestricted tetrahedralization problem and its all-mesh counterexample criterion. OpenAI Codex developed the path certificate and finite checker.
