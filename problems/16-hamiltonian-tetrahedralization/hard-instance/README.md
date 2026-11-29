# The 84-vertex obstruction to every pulling apex

The coordinate file realizes the construction of Escalona, Fabila-Monroy and Urrutia from §4.1. Every vertex fails as a pulling apex. Each of the 84 vertices has integer coordinates and the 164 facets are indexed from zero. This is a concrete instance of the authors’ obstruction. The graph is selected from Brendan McKay’s data. [Section 4.1 and Figures 3–5](https://arxiv.org/pdf/1210.5484) · [McKay’s polyhedral graph catalogue](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html)

## Reproduction

Run from this directory with Python 3.10 or newer and assertions enabled.

```sh
python3 generate.py
python3 verify.py --check-coplanarity
```

The construction uses the first record of the included 933-byte `nonham38m4.pc` file. McKay releases this dataset under CC BY 4.0. The generator checks its SHA-256 before use. The verifier confirms the strict support of 164 distinct triangles of the input coordinates. This proves that the listed triangles are exactly the facets. Each of the 84 points occurs as a vertex of a strictly supporting triangle and is therefore extreme. A 3-polytope with that many vertices has at most 164 facets by Euler’s formula. The optional last test verifies that all 1,929,501 quadruples have nonzero determinant. [Original data](https://users.cecs.anu.edu.au/~bdm/data/nonham38m4.pc) · [Data license](https://users.cecs.anu.edu.au/~bdm/data/) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

## Sphere and realization

Start with the tetrahedron on labels 0,1,2,3. For each label A in turn, use the original facet ABC where B and C follow A by one and two cyclically modulo four. Insert v into the face ABC and then w into ABv, subdividing each triangle into three. Replace the single triangle Avw by a copy of the triangulated sphere dual to the 38-node graph H with one face removed. Use the same removed face in all four copies, the one dual to the first cubic vertex of H. Identify that face’s boundary with Avw in the order in the generator. The four attachment triangles have pairwise disjoint vertex sets. Each copy brings 18 additional vertices, giving 4 + 4(2 + 18) = 84 vertices.

The four auxiliary triangles at ABC have dual path ABw, Bvw, BCv, CAv. The three edges to the copy occur at ABw, Bvw, CAv. The three edges to neighboring original faces occur at ABw, BCv, CAv. This describes the ports in Figures 3–4 of the cited paper by incidence. It also settles the ambiguity in the prose labels there.

The generator fixes a triangular outer face at (0,0), (1,0), (0,1), and solves the barycentric equilibrium equations at the other 81 vertices over the rationals. It lifts the triangular drawing by continuing affine planes across edges. Their gradient differences are unit-weight edge vectors rotated by 90 degrees and pointing to the next face. The offset preserves heights along the shared edge. The code checks consistency across every interior edge and every incident face, subtracts the affine plane through the outer vertices and rounds to a decimal grid. The first strictly supporting grid is at scale 10¹⁰. The strict supporting-plane test is an independent geometric certificate for the rounded output.

## Proof that all 84 pulling apices fail

Write D for the dual graph of the sphere. In each of the four patches the 37 dual nodes induce H minus one vertex s. The three edges leaving the patch meet its three distinct nodes formerly adjacent to s. The verifier reconstructs the triangle incidences to test this for each copy. It proves directly by exhaustive depth-first search that H admits no Hamiltonian cycle. Fixing one starting node preserves every possible cycle. At each prefix, every unseen node needs two neighbors among the unseen nodes and the prefix endpoints. Pruning when this fails and recursively trying every remaining adjacent unseen node exhausts all completions. Closing back to the first node is required after the final step. The search visits 32,968 prefixes.

Choose an arbitrary primal vertex p. Pulling at p gives one tetrahedron over each facet missing p. Two such cells share a triangle exactly when their base facets share an edge. Its dual is therefore the subgraph of D obtained by deleting the nodes of facets containing p. The four patches have disjoint primal vertex sets, since they attach at disjoint triangles. Hence at least three copies of H−s retain all 37 nodes after any deletion. Some edges to the exterior may be removed.

Suppose a spanning path existed in the deletion. At most two intact copies contain path endpoints, leaving an intact copy with neither endpoint. The path visits vertices both inside and outside that copy. It must cross its boundary a positive even number of times, and the boundary has at most three edges. Consequently there are precisely two crossings, enclosing one segment visiting all 37 nodes of the copy. Its endpoints are distinct former neighbors of s. Restoring s and its two incident edges to this segment gives a spanning cycle of H, a contradiction. This argument covers the 84 pulling tetrahedralizations. General tetrahedralizations involve additional choices.

## Why the four geometric seams are triangles

This argument applies to every convex realization of this combinatorial sphere. For any of the four attachment triangles abc, its three sides are exposed polytope edges. In the plane through a,b,c an exposing plane for edge ab cuts out the supporting line ab, with c on the interior side. Applying the other two edge inequalities gives that the entire polytope section is exactly the triangle abc. Its interior meets the polytope interior because the triangle is nonfacial. Cutting along it produces two convex pieces with the stated triangular seam. They have no additional vertices, since a crossing edge of the original polytope would have to meet the seam in its relative interior, which lies inside the polytope.

Take one tetrahedron incident with the seam from each side. The segment joining their opposite vertices meets the seam, by convexity. It meets its relative interior because any point of the segment on an exposed edge would force both ends into that edge. Their union is therefore a triangular bipyramid, admitting the replacement by three tetrahedra about that segment. This verifies the local geometry of cycle-splicing constructions that use the seams, including realizations with nonfacial coplanarities.
