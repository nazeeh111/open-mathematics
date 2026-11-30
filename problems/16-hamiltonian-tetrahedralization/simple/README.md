# Every simple convex 3-polytope has a Hamiltonian vertex tetrahedralization

Let P be a convex 3-polytope in which exactly three edges meet at each vertex. There is a vertex v and a triangulation of every facet avoiding v such that the cones from v form a tetrahedralization with a Hamiltonian path through its face-adjacency dual. **Any one original facet may be prescribed as an endpoint contact.** All tetrahedra use only original vertices. The statement applies to every convex realization of the given faceting, with arbitrary polygon sizes and coplanarities. Facets can be triangulated independently in this construction. A lexicographic pulling triangulation would additionally require one common vertex order for those choices.

The argument establishes the existence asked for in entry 16 on the full class of simple polytopes. The same argument supplies a criterion on a disk for other polytopes. For arbitrary vertex degrees the needed forest coloring need not exist. In particular there are simplicial examples for which every single-apex tetrahedralization fails. [Universal question](https://topp.openproblem.net/p29) · [Published single-apex obstruction](https://arxiv.org/abs/1210.5484)

The [one-exception theorem](one-high.md) extends existence to any convex 3-polytope with just one vertex of degree greater than three, of arbitrary degree.

The [spanning-trail criterion](trails.md) characterizes every fixed apex on arbitrary convex polytopes with free endpoints.

## A disk criterion with prescribed contacts

Fix a vertex v of any convex 3-polytope. The facets avoiding it form a closed polygonal disk D on the sphere. Indeed, the facets through v form the disk bounded by their outer chains between consecutive neighbors of v. Different such facets intersect only in v or a common edge incident to v. The complementary closed disk has the same simple boundary, called the rim below. Choose two distinct rim edges e and f. A path is to begin and finish in base triangles incident to e and f respectively. Coning these two triangles to v gives the endpoint cells.

**Criterion.** D admits a triangulation of its polygons with such an edge-adjacent spanning triangle path if and only if its vertices can be colored red and blue with the following properties:

- The only bichromatic rim edges are e and f.
- The graph consisting of all monochromatic original disk edges is a forest.

For necessity, trace an arc through the interiors of the triangles in the proposed order, using a crossing point in the relative interior of each shared edge and beginning and ending inside the two designated rim edges. In each triangle join its entrance and exit by a straight segment. This is a simple boundary-to-boundary arc and meets every triangle interior. Color the disk vertices by the two sides of the arc. A traversed edge is crossed just once, so its endpoints have opposite colors. Every untraversed edge avoids the arc and has equally colored endpoints. A monochromatic cycle would separate off a nonempty region of triangles away from the arc. More explicitly, in the entire disk triangulation a simple edge cycle has a nonempty disk side; the spanning arc must enter its interior to visit those triangles. As it has both endpoints on the outer rim and avoids the cycle, this is impossible. This excludes a cycle of original monochromatic edges as well.

For sufficiency, regard the disk map as a plane graph with one extra face outside the rim. Form a graph K on its faces by retaining in the planar dual just the edges dual to bichromatic original edges. It is connected. Indeed, the complementary primal edges form a forest, extendible to a primal spanning tree. The duals of the edges complementary to that tree form a dual spanning tree contained in K. Every degree of K is even because color changes around a cyclic face alternate. The outside face has degree exactly two. Parallel edges in K cause no change in this argument.

**A single tour without crossing transitions.** Place a small disk around each node of K and initially pair consecutive incident edge ends within each disk, using disjoint arcs. Following these transitions partitions all edges into closed circuits. If there is more than one circuit, connectedness gives a node touched by different circuits. In its small disk there are two arcs of different circuits incident with a common complementary region: the arcs partition the disk, and their incidences with the regions form a connected graph. Reconnect the two arcs on opposite sides of a narrow corridor in the common region. This changes the local matching, keeps it noncrossing, and joins the two circuits to one because their cut arcs belonged to different circuits. Repeat. We get an Euler circuit with noncrossing pairs of edge ends at every node. The degree-two outside node already has its unique matching. This is the noncrossing Euler tour property used by Tsai and West. [Tsai and West, *A new proof of 3-colorability of Eulerian triangulations*](https://doi.org/10.26493/1855-3974.193.8E7)

**Realizing the transitions inside a facet.** Take a convex polygon with both colors on its boundary and a noncrossing matching of its bichromatic sides. We triangulate it so that each triangle has both colors. Tracing between the two bichromatic sides of each triangle must induce the designated matching and visit every triangle.

When just two boundary sides change color, there are two monochromatic runs. In cyclic order write them as a₁,…,aᵢ and b₁,…,bⱼ. Use the triangles b₁aₖaₖ₊₁ and a₁bₖbₖ₊₁ for all available consecutive pairs. These two fans meet along a₁b₁ and triangulate the polygon, including when one run is a singleton. The colored transitions form one path: each triangle has two bichromatic sides, its dual is a tree, and the only exits are the prescribed two sides.

With at least four bichromatic sides some matched pair is consecutive among those sides in cyclic order, by noncrossing. The vertices between them form a monochromatic run. Join its two flanking vertices of the other color by a diagonal, and fan the cut-off polygon from one flanking vertex. The triangles in the fan are mixed and their transitions pair exactly the two designated sides. The new diagonal is monochromatic. Induct on the remaining polygon, which still has at least two bichromatic sides. Every triangle of each fan is visited. Distinct original facets agree on their common original edge, which remains unsubdivided.

Now remove the outside node from the tour and follow the realized transitions through D. The result is one path from e to f, visiting each triangle exactly once. Coning all these triangles from v gives nondegenerate tetrahedra. Every ray from v through the interior of P ends in a facet avoiding v, and its last point is unique. This proves covering and proper intersections by the radial parametrization, including the boundary by closure, or equivalently by the standard subdivision of P into the pyramids over the facets avoiding v. Sharing consecutive triangle edges gives shared tetrahedron faces. The criterion follows.

The connection of two induced forests to dual Hamiltonicity in triangulated spheres has classical antecedents. Here the original polygonal facets, their independent triangulations and the two specified rim contacts are part of the construction. [Stein, *B-sets and planar maps*](https://msp.org/pjm/1971/37-1/pjm-v37-n1-p20-p.pdf)

## Choosing an apex and coloring a simple polytope

The facet-adjacency dual S of a simple polytope is a simple triangulation of the sphere. Start at any facet A, including a facet where an endpoint contact is requested. Some edge AB in S belongs to just the two facial triangles as three-cycles. To see this, the neighbors of A form a cyclic link. Edges joining nonconsecutive link vertices lie in the complementary disk and do not cross. Complete these chords to a triangulation of their polygon. An ear vertex B is incident to no such chord. For a three-vertex link use any B. The common neighbors of A and B are then exactly the two neighbors of B along the link. Choose either incident triangle ABC of S. Its primal vertex is the apex v.

The rim consists of three chains, one in each of A,B,C, joining the three neighbors of v. Each such corner has valence three, with two rim edges and the edge to v. A chord means a true disk edge joining rim vertices nonconsecutively. It cannot touch a corner. It cannot join two vertices of the same chain, since a polytope edge between vertices of one convex facet must be a side of that facet.

Nor can a chord join an interior vertex of the A-chain to an interior vertex of the B-chain. The two distinct facets containing such a chord each share an edge with A at its first endpoint, by simplicity, and each share an edge with B at its second endpoint. Neither facet is C, since the A-chain interior is outside C. This gives two common neighbors of A,B in addition to C, a contradiction. Thus every chord joins an interior point of the C-chain (a polygon vertex) to one of the other two chains.

Color the entire C-chain red, including its endpoints, and the remaining rim vertices blue. Each color induces a path on the rim and all chords are bichromatic. The two color changes lie one in A and one in B. Extend the coloring to the interior vertices in any order. Each has at most three earlier neighbors; choose a color occurring on at most one of them. A newly created monochromatic cycle would need two distinct earlier neighbors of that color. This proves the forest condition and the disk criterion supplies the required traversal. At its two ends the cone triangles on the rim color changes lie in A and B. This also proves the prescribed-one-facet assertion. For incident facet sizes a,b,c the rim has a+b+c−6 vertices, and triangulating the disk gives exactly 2n+2−a−b−c tetrahedra for n vertices.

## Which individual apices work?

There is a sharper test for a fixed apex of a simple polytope. The mandatory rim chords partition D into regions, and their region adjacency is a tree because each chord splits one disk in two. A single-apex Hamiltonian tetrahedralization exists **if and only if this tree is a path**, allowing a singleton. Necessity allows both ends anywhere. In a cone mesh every base triangle lies on a facet avoiding the apex: a face opposite v could have no second tetrahedral owner, and a facet containing v would give zero volume. At each true chord the base triangulation has exactly one adjacency across the separation. A spanning path must traverse every such cut once. Its two endpoints must lie on opposite sides of every tree edge, forcing the tree to be a path.

For sufficiency choose one rim edge in each terminal region, or any two distinct rim edges if there are no chords. Changing color only on these edges gives two monochromatic rim runs. Every chord separates the two chosen edges, so its own endpoints have opposite colors. Extend the coloring and apply the criterion. More generally the same proof with *prescribed rim edges* works when every chord separates those edges and the interior vertices can be ordered with at most three earlier neighbors, counting the whole rim as earlier. This last sufficient condition can apply also to nonsimple polytopes.

For example, cut off three vertices of a tetrahedron and try coning from the untouched fourth. Three mandatory chords surround the three truncated corners in the disk, so this apex fails. Another apex succeeds. Thus the choice of v in the existence proof matters.

## Why a facet can need several visits

Let Q be any simple convex polytope with k≥5 facets and truncate all its vertices shallowly. The resulting simple P has k old facets and 2k−4 new triangular facets, no two of the latter adjacent. Every apex is incident to two old facets and one new triangle. A facet path through the facets avoiding this apex would therefore have to visit 2k−5 independent new triangles with only k−2 old facets to separate them. A path allows at most k−1 such separated visits. Since 2k−5>k−1, the [whole-facet path criterion](../facet-path.md) fails at every apex. In a Hamiltonian base-triangle order there must be at least k−4 old-facet visits beyond the first visit to each. The proof above permits them. A fully truncated triangular prism is the k=5 example.

## Reproduction, attribution and verification scope

Run from this folder with Python 3.10 or later. Input to [cone.py](cone.py) is a list of cyclic facet vertex lists, or a JSON object containing them under `facets`. Labels are integers and the facet lists must describe the true unsplit facets of a simple convex polytope. Output gives the apex and the tetrahedra in spanning-path order. For a specified apex a JSON null denotes failure at that apex only.

```sh
python3 check.py mckay38-input.json
python3 cone.py mckay38-input.json
python3 cone.py mckay38-input.json --contact-facet 0
python3 cone.py mckay38-input.json --apex 1
```

The [independent certificate checks](check.py) test distinctness and consecutive tetrahedron adjacencies, count each facet's triangles, recover the boundary cycles and exclude crossing diagonals. For rational coordinate fixtures they check supporting planes, coplanarity, nonzero tetrahedral volume and equality with the hull volume. They verify the 21-cell path on the fully truncated triangular prism, including every possible specified endpoint facet and every apex, and the failed apex and nine-cell alternative on the three-corner truncation. They also check 64 cells on the first 38-vertex cubic graph in the project's [McKay data](../hard-instance/README.md). Its source, license and embedding are recorded there.

As a finite regression check, the constructor and the independent facet checker also accepted all 1,555 cubic polyhedral maps on 4 through 18 vertices in the plantri dual lists (counts 1, 1, 2, 5, 14, 50, 233, 1249). Using the project's [pinned plantri build](../obstruction/small/README.md), run the following from this folder with its executable on the search path. The all-size theorem uses the proof above.

```sh
for k in 4 5 6 7 8 9 10 11; do plantri -ad "$k"; done | python3 check.py --plantri
```

[ForestColor.lean](../lean/ForestColor.lean) proves the forest-extension lemma for arbitrary symmetric adjacency: a two-coloring with no monochromatic simple cycle extends preserving all earlier colors whenever each added vertex has at most three earlier neighbors. It compiles in Lean 4.19 without `sorry` or added axioms. The noncrossing tour, polygon realization, apex selection and geometric coning arguments are proved above. The entire simple-polytope theorem and the unrestricted question are outside that kernel verification.

Nazeeh Abdul-Hadi selected the problem and specified the vertex-only, face-adjacency and all-tetrahedralizations requirements. OpenAI Codex developed the facet-disk argument, implemented the construction and checks, and formalized forest extension. The result is recorded as partial progress on the unrestricted question. No priority claim is made.
