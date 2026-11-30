# One vertex may have arbitrary degree

**Theorem.** Let P be a convex 3-polytope with at most one vertex of degree greater than three. It has a tetrahedralization using only its vertices whose tetrahedra share an apex and whose triangular-face adjacency dual has a Hamiltonian path. When there is a unique exceptional vertex x, the apex can be chosen among the degree-three vertices. The degree of x and the number and sizes of the facets are unrestricted.

For a simple polytope the [simple-polytope theorem](README.md) already gives the construction. Suppose x is the unique exceptional vertex. Write N(x) for its neighbors along true polytope edges. We will choose a simple apex v with incident facets A, B and C. The facets avoiding v form a disk. Its rim is the union of one chain in each of A, B and C, meeting at the three neighbors of v. Color the whole C-chain red, including its endpoints, and the rest of the rim blue. There are exactly two color changes. The aim is to extend the coloring so that the monochromatic edges form a forest.

Recall why this suffices. In the plane graph of the disk, include an outside face and take the duals of the bichromatic edges. They form a connected spanning graph because the complementary primal edges are a forest. Its degrees are even and the outside face has degree two. A noncrossing Euler tour in this graph prescribes pairings of the bichromatic edges of each original facet. Triangulating the facet to realize its pairing turns the tour, opened at the outside face, into a Hamiltonian triangle path. Coning from v gives the desired tetrahedra in every convex realization. The [disk proof](README.md#a-disk-criterion-with-prescribed-contacts) gives the construction and its converse for specified rim contacts.

## When a facet avoiding x contains two of its neighbors

Call that facet C and choose distinct y,z in C ∩ N(x). Use y as apex. Its two other facets A,B meet along yx, so x is the corner opposite the C-chain. The edge xz belongs to the disk for y. If z is in the strict interior of the C-chain, xz is a rim chord. A chord from the interior of the A-chain to the interior of the B-chain would cross it, since their endpoints alternate around the rim. If z is an endpoint of the C-chain, it is also a neighbor of y. The facet through yx and yz contains the three edges of triangle yxz, so convexity makes that facet the triangle itself. Its chain has no interior vertex, again precluding any chord between the two chain interiors.

No true chord joins vertices of a single incident facet, since an edge between two vertices of a convex polygonal facet must be a side. Simple rim corners already use all three incident edges. The exceptional corner x can send a chord only to the interior of the C-chain, since the other chains lie in its incident facets A,B. It follows that all chords are bichromatic. The two monochromatic rim runs therefore induce forests. All vertices strictly inside the disk are simple, so in any insertion order each can take a color occurring on at most one earlier neighbor. No monochromatic cycle is created.

## When each facet avoiding x contains at most one of its neighbors

Use the plane facet-adjacency dual of P. Its only nontriangular face X corresponds to x. Taking X as the outer face gives a triangulated disk whose boundary has length at least four. Its boundary is induced: if two facets through x share an edge, their intersection is that edge and contains x, so they are consecutive around x.

There is an edge AB joining two disk-interior vertices such that the only common neighbors of A,B are the third vertices of its two incident triangles. Here are the details.

- If a nonfacial three-cycle exists, choose one whose enclosed disk is inclusion-minimal, taking the side away from the outer face. It contains a strict interior vertex p. Any three-cycle through p bounds a subdisk properly inside the chosen one. Such a cycle must be facial by minimality. If p has a neighbor strictly inside the chosen disk, take their edge. Otherwise p's neighbors must all be corners of the chosen triangle, so all three corners are neighbors by minimum degree three. At least one corner is off the outer boundary, because an induced cycle of length at least four contains no triangle. Join p to this corner.
- If there is no nonfacial three-cycle, any interior-to-interior edge works. Suppose no such edge exists. Each triangular face then has exactly one interior vertex, since the induced outer cycle contains no triangle. Every nonboundary edge has an interior endpoint, so adjacent triangles share their unique interior vertex. Edge adjacency connects all triangles of the disk, giving a single hub. The hub's primal facet avoids x and contains every neighbor of x: each boundary edge of X corresponds to a different primal edge out of x, and its incident triangular face puts the other endpoint on the hub facet. This contradicts the assumption of this case.

Use either primal endpoint v of the edge shared by the facets A and B. Its incident facets are A,B,C for some C, since neither A nor B contains x. A rim chord joining strict interiors of the A- and B-chains would have simple endpoints (x is on neither chain). At the first endpoint both facets of the chord would share an edge with A; at the second both would share an edge with B. Neither facet could be C, since a strict interior vertex of the A-chain does not belong to C. This would give at least three common neighbors of A,B in the dual, a contradiction. All corners are simple, since they belong to A or B. Every chord thus joins the C-chain to the remainder and is bichromatic.

If x is on the rim, it is already red on C, and the remaining vertices are simple. If x is strictly inside the disk, C avoids x. Color x red before processing the other interior vertices. It has at most one red rim neighbor by the assumption on C, so its addition preserves both forests. Greedy extension through the remaining simple vertices finishes the proof.

The two cases exhaust the possibilities for the exceptional vertex. Both constructions use the original coordinates and vertices.

## Reproduction and verification scope

Use cyclic true facet lists, with the same input conventions as [cone.py](cone.py). The constructor identifies the exceptional vertex from facet incidence and searches the finite witnesses from the appropriate proof case. It verifies the rim chord colors and the exceptional insertion condition before assembling the triangles.

```sh
python3 check_one_high.py --save-example truncated-square-pyramid.json
python3 one_high.py truncated-square-pyramid.json
```

The square pyramid exercises the first case and gives two tetrahedra. Truncating its four base vertices leaves a single nonsimple vertex and exercises the dual-disk argument, giving 12 tetrahedra. The checker verifies polygon triangulations, path adjacency, supporting planes and volumes at exact integer coordinates. In the truncated example the exceptional vertex itself cannot be used as a cone apex for a Hamiltonian mesh: the four triangular corner facets avoiding it are separated from the remainder by four distinct mandatory rim chords.

The implementation also produced checked paths for all 99 combinatorial types with one nonsimple vertex on 5 through 11 vertices in the project's [pinned plantri enumeration](../obstruction/small/README.md). At 11 vertices five types used the second case. These finite checks are reproducible with the same plantri executable on the search path.

```sh
for k in 5 6 7 8 9 10 11; do plantri -pc3m3a "$k"; done | python3 check_one_high.py --plantri
```

Lean 4.19 kernel-checks the [color extension with a prescribed shade](../lean/ForestColor.lean) in `ForestColor.cycle_free_coloring_extends_with_shade`. The first added vertex can have arbitrary degree, provided at most one earlier neighbor has its assigned color. Every later vertex has at most three earlier neighbors. The theorem preserves the initial colors and the assigned shade and excludes monochromatic simple cycles. Its reported axioms are only `propext`, `Classical.choice` and `Quot.sound`. The dual-disk edge selection, polygon triangulation and geometric coning steps are proved above and in the linked disk criterion. The entire theorem has not been verified end to end in Lean.

Nazeeh Abdul-Hadi selected the universal problem and the vertex-only, triangular-face and all-tetrahedralizations standard. OpenAI Codex developed this extension, implemented the construction, and checked its scope. This is a positive result for a restricted class. The unrestricted problem is still listed as open, and no priority claim is made. [Open Problems Project, problem 29](https://topp.openproblem.net/p29)
