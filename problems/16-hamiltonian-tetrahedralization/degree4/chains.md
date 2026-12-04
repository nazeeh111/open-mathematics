# Long chains of degree-four vertices

**Theorem.** A four-connected simplicial convex 3-polytope with at most twelve vertices of degree greater than four admits a Hamiltonian vertex tetrahedralization with one common apex. There is no bound on the total number of vertices. Another sufficient condition, independent of both counts, is that every facet contain a degree-four vertex. Under this condition the boundary dual itself has a Hamiltonian cycle.

## Decomposing the sphere

Outside the octahedron, three degree-four vertices cannot form a facial triangle: the three tips opposite its three sides must be distinct (a coincidence gives a tetrahedral clique), and degree four forces them to form a second triangle. Four-connectivity requires that second triangle to be facial, exhausting the sphere. A tetrahedral clique in a larger sphere likewise forces a separating triangle. At a degree-four vertex its degree-four neighbors must therefore be nonconsecutive in its link, so it has at most two.

Each component of the degree-four vertices is thus a path or a cycle. For a path with at least two vertices, write its sequence as r₁,…,rₖ. The two faces at a path edge supply two common poles u,v. At each internal path vertex the previous and next rim neighbors are opposite in its link, so the same poles continue along the path. There is one further rim neighbor A at the first vertex and B at the last. If the rim closes, the two cones over this rim cycle already tile the sphere, giving a bipyramid. The same conclusion holds for a cycle component. A bipyramid has a Hamiltonian cone from a pole. In the other cases A and B are distinct; the poles and both ends are outside the component and have degree greater than four. The entire component star consists of the triangles from u and v over successive edges of the sequence A,r₁,…,rₖ,B. For a singleton use either choice of opposite neighbors as poles. In all cases the star is a quadrilateral disk with boundary u,A,v,B.

Removing the interiors of these disks leaves a simple connected plane graph on the h vertices of degree greater than four. Indeed each removed disk has a connected boundary and disk interiors are disjoint: any facet containing degree-four vertices from two components would make them neighbors. The complementary faces are exactly q chain disks and t original triangles containing no degree-four vertex. Counting edges and faces on the sphere gives t+2q=2h−4.

## When every facet meets a chain

If t=0, the graph of patches under shared-side adjacency is connected and four-regular. Each patch has a two-row ladder of at least two columns in the boundary dual. It realizes either noncrossing pairing of the four external contacts while visiting all triangles. One pairing takes both horizontal rows. For the other split the columns into two nonempty consecutive subladders. In each, traverse both rows using the rung at the end away from its two prescribed contacts. This includes a subladder of one column.

Make either noncrossing pairing at each patch. The resulting strands partition all patch-to-patch edges into circuits. If several circuits remain, two different ones share a patch by connectivity. Switching its pairing to the other noncrossing pairing joins those two circuits into one. Iterate, then realize the final pairings by the ladder paths above. This gives a Hamiltonian boundary cycle and hence a [successful cone](../facet-path.md). More generally, this proof still works if all triangular faces of the reduced graph can be paired across common sides and those sides form a forest: remove the dual edges of the selected sides. Each triangle now has two contacts with forced pairing; the remaining dual is connected since a separating dual cut contains a primal cycle. The same circuit merging works at four-contact patches.

## When triangles remain

Shorten each chain to one internal vertex for odd k, two for even k, retaining both ends and poles. This is a combinatorial reduction. It need not be performed by moving vertices of the actual polytope. The smaller sphere remains a simple four-connected triangulation. To remove an internal vertex, insert the shortcut from its predecessor to its successor. These two were nonadjacent and have only the poles as common remaining neighbors, by the private neighbor lists; hence no separating triangle is created. In the last step from two internals to one, a further common neighbor could only come from an edge AB. In that case uAB and vAB would be facial, already closing the entire polytope as a bipyramid. Other shortenings add no edges between original high vertices and do not alter a different component's private neighbor lists.

With t>0, parity in the counting identity gives t≥2 and q≤h−3. The shortened order is at most h+2q≤3h−6, at most 27 for h≤11. By polyhedral duality and Steinitz's theorem this abstract sphere is a valid input to the finite boundary graph classification. If its boundary dual has a Hamiltonian cycle, lift that cycle by lengthening each shortened ladder two columns at a time. The two-row substitution preserves the outside contacts of each column, as in the [strip lemma](../factors/strip-cones.md); the proof there applies to a cycle as well. Then choose an apex on the original sphere.

Otherwise the dual is a non-Hamiltonian cyclically four-connected cubic polyhedral graph of order at most 50. The [high-degree apex checker](chain-apices.py) finds a spanning triangle path after deletion of an apex of degree at least five in **all 181** such catalogue records. At dual orders 42, 44, 46, 48 and 50 the counts are respectively 3, 3, 19, 30 and 126. There are none of smaller order. Completeness is the published enumeration dependency. [McKay's plane graphs](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html)

The chosen apex cannot be a private internal vertex of any shortened chain, since these have degree four. If it is a pole, the surviving single row lengthens by subdivision. If it is an end, only the first or last column is deleted, and at least one full column survives because the shortened patch has at least two. Otherwise both rows survive. The strip substitution lifts the path with its outside contacts in each case, independently across all patches. Coning in the original realization gives positive tetrahedra meeting in full faces. This proves the numerical theorem.

For a separate exact test with arbitrary h, shorten every ladder longer than five columns to four or five columns according to parity. The [signature proof](ladder-states.md) preserves the existence of a successful apex in both directions, including a private apex in a shortened patch. With at most four retained internal vertices per component, this reduces the pulling question to at most h+4q≤5h−8 vertices in the nonbipyramidal case.

## Reproduction and scope

From the problem folder run the following with the [pinned catalogue files](../catalogue/README.md). The first directory contains the nonham42m4 through nonham48m4 planar-code files (even orders). The last argument is the [cyclically four-connected order-50 input](../catalogue/order27.md).

~~~sh
python3 degree4/chain-apices.py SOURCE_DIRECTORY /path/to/nonham50c4.pc
python3 degree4/chain-lift.py
python3 degree4/ladder-states.py
~~~

The local path checks cover 29 contact patterns and 3,192 lifts on four sphere fixtures. The classification, circuit joining and geometric lifting in this theorem are written arguments outside Lean. Nazeeh Abdul-Hadi specified the unrestricted problem and the all-tetrahedralizations counterexample criterion. OpenAI Codex developed the chain reduction and certificate checks.

## Twelve vertices of degree greater than four

The [two-triangle traversal](triangle-cover.md) raises the numerical bound to **twelve**. For h≤12 and t≤2 use that traversal directly (or take a pole in the bipyramid case). Otherwise t≥4, giving q≤h−4 and shortened order at most h+2q≤3h−8≤28. Through 27 apply the proof above. At order 28 equality requires that every chain was shortened to two internal vertices, since using even one singleton would lower the bound. Every apex of the reduced sphere is then safe for lifting: a private apex removes at most two of the three columns, leaving a full column to expand. A pole leaves one row and an end removes only one column. The [prime order-28 theorem](../catalogue/order28.md) gives a successful cone on this reduced sphere. Thus any four-connected simplicial counterexample requires at least thirteen vertices of degree greater than four and at least four facets with no degree-four corner.
