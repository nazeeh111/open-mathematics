# Exact membranes for tetrahedralizations met by two vertices

Let P be a convex three-dimensional polytope with simplicial boundary, and let a,b be vertices that belong to no common boundary facet. A **two-hit mesh** is a vertex-only tetrahedralization in which every tetrahedron contains a or b. The following describes all such meshes, without an assumption of regularity or general position.

Project parallel to b−a onto a transverse plane, and write O for the common image of a,b. Every two-hit mesh determines a simple cycle C of true boundary edges, avoiding a,b, whose projected polygon is embedded and strictly star-shaped about O: every segment from O to its boundary, apart from its boundary endpoint, lies in its interior. The two boundary disks bounded by C are denoted Da and Db, with a in Da and b in Db.

Orient the projected rim counterclockwise viewed from the direction of b−a. The induced orientation on the boundary of Da, with its hull facets oriented outward, must be opposite to this rim orientation.

The remaining data are a straight-line triangulation Γ of this projected polygon, using either its rim vertices alone or its rim vertices and the single interior vertex O. Lift rim vertices to their original points. If O is a vertex, lift it to c=(a+b)/2. Every lifted triangle must have its plane strictly separating a and b. In particular, projected triangles must have nonzero area. A triangle **without O as a vertex** is subject to this test even when its projected interior or an edge contains O.

Conversely, every such choice gives a two-hit mesh. Cone from a over the boundary triangles of Da, and from b over those of Db, omitting flat cones. For each lifted triangle τ without c, include both aτ and bτ. For each triangle cij, include the single tetrahedron abij. The two cones acij and bcij are exactly its subdivision at c. These constructions recover every two-hit mesh, and the original mesh determines its rim and its triangulated disk uniquely.

## Why projection loses no membrane information

If ab is an edge of the mesh, subdivide it at c. Since the poles are noncofacial, its relative interior lies inside P. Every refined tetrahedron then contains exactly one pole. The closed stars of the poles cover P with disjoint tetrahedral interiors. Their intersection M is a properly embedded disk, by the [two-star link argument](two-hit.md#a-boundary-cycle-forced-by-two-vertices). Its boundary is the boundary color-change cycle C. The disk contains neither pole.

Projection is injective on M. Normalize a=(0,0,0), b=(0,0,1). Suppose two different membrane points have the same nonzero planar coordinate q, with heights h_x<h_y. The segments from a to y and from b to x meet at the common radial parameter t=1/(1+h_y−h_x), strictly between zero and one. The relative interior of the first segment has a carrier simplex containing a; that of the second has a carrier containing b. A geometric simplicial complex has a unique carrier at each point, and the refined complex has no simplex containing both poles. This is impossible. On the pole line, two distinct membrane points similarly make the interiors of the segments from a to the higher point and from b to the lower point overlap. All points of P on this line lie in ab, so this also gives a contradiction.

Thus M is the graph of a continuous piecewise affine function over its projected disk. The segment ab meets M in its interior: it joins the two star regions, neither endpoint is in M, and the interior of ab is interior to P. Consequently O is interior to the projected disk.

For z in M and 0<t<1, the two points (1−t)a+tz and (1−t)b+tz have carriers containing their respective poles. The segment joining them must meet M and projects entirely to t times the projection of z. Its intersection with M lies inside P, since no boundary supporting plane can contain both poles. Proper embedding and injectivity therefore put that projected point in the interior of the projected disk. This proves strict star-shapedness.

Every original vertex of M lies on the boundary of P and hence, by proper embedding, on C. The only possible interior vertex is c. If ab was absent there is no new vertex. If ab was present, c is interior and projects to O. Every membrane triangle is the common face of its incident a-owned and b-owned tetrahedra. Their opposite vertices a,b are strictly on opposite sides of its plane, so the plane meets ab in its interior and its projection is nondegenerate. The boundary facets owned by each pole are precisely the two disks Da and Db. In particular, all facets containing a belong to Da, and all those containing b belong to Db. The face opposite the pole of a refined tetrahedron is either exterior or on the membrane, since a second tetrahedron with the same pole over that very face would coincide with the first. This exhausts the listed cells.

## Why the converse is a geometric mesh

Orient P outward and orient Γ toward b, meaning its oriented normal has positive scalar product with b−a. Choose the side disks accordingly, so that ∂Da=−∂Γ and ∂Db=∂Γ. Before merging midpoint pairs, the oriented tetrahedral chain is

    a*Da + b*Db + a*Γ − b*Γ.

Repeated-vertex cones are zero. The cone boundary identity gives boundary Da+Db exactly: all membrane faces and all cones over rim edges cancel. Strict separation gives positive geometric orientations to a*Γ and b*(−Γ); convexity gives positive orientations to every nonflat exterior cone. For a midpoint triangle, the pair of positive cones merges to the positive tetrahedron abij.

There is also a direct reason these cones do not fold over one another. Write the lifted membrane as z=f(q), again with poles at heights zero and one. On each triangle its plane is z=ℓ(q)+β, and strict separation is exactly 0<β<1. Along a radial line q=tu,

    d(f(tu)/t)/dt = −β/t² < 0,
    d((f(tu)−1)/t)/dt = (1−β)/t² > 0.

The functions are continuous across triangle edges. Hence a ray from either pole meets the membrane at most once. For a coverage and conformity proof that includes coplanarities, apply the [face-balance multiplicity and carrier argument](../obstruction/balance.md#which-selections-are-triangulations) to the positive chain above. At a generic interior point its multiplicity is one, since its only boundary is the oriented hull. Distinct cell interiors are therefore disjoint, and every interior face has its exact labeled opposite owner. A short generic arc through the star of any intersection point propagates its minimal carrier across shared faces, proving that any two cells intersect in precisely their common labeled face, if any. This reasoning also works in the refined vertex set with c: multiplicity one follows from the prescribed *entire* exterior boundary. Merging the midpoint pairs recovers a conforming mesh without c.

## A fixed rim can require a different filling

The [eight-vertex example](fan_gap.py) has poles 0,1 and rim 3–4–6–5–3. Its full fan from O has ten tetrahedra. Deleting the four tetrahedra 0135, 0146, 0567 and 1256 leaves six isolated dual vertices. A spanning path broken at four cells could have at most five components. The full fan therefore fails. The alternative filling uses the rim diagonal 3–6, with triangles 346 and 356 coned from each pole. It also has ten tetrahedra, and its dual has the explicit spanning path in the checker. Run `python3 fan_gap.py` to verify both geometries by exhaustive enumeration, reconstruct both rims and check the cut and path.

More generally, if the rim has length k, a disk without O contributes 2(k−2) tetrahedra in addition to the exterior cones. A disk with O of degree j has k triangles by Euler’s formula. Its j central triangles contribute one tetrahedron each and its other triangles contribute two each, totaling 2k−j. A full fan has j=k. An [84-vertex full-fan certificate](interface84.md) also separates the choice of a membrane from the choice of two lifting heights.

## Using the rim to exclude pole pairs

For a protected patch bounding a copy of the [37-cell fragment](two-hit.md), omit the patch from the count if either pole is a vertex of any of its triangles. Each remaining patch with no internal patch edge on the rim is monochromatic by face connectivity. Its 37 exterior cones require a separate endpoint in a spanning dual path. Thus a candidate rim must cross internal edges of all but at most two of the remaining patches, for every filling of the rim.

The [rim test](rim_blocks.py) uses a directed graph on the angularly ordered projections of nonpoles. Orient permissible hull edges through a positive angle less than half a turn. A circular rim has exactly one edge across the angular cut. Fixing that edge leaves an increasing path problem. At each vertex propagate the masks of patches hit by those edges. Failure for every wrap edge certifies exclusion over every two-pole mesh for the specified pair. Passing establishes only that an angular cycle meets this necessary condition.

On the [170-point realization](sparse-weights.md) with eight patches, 12,363 of the 13,861 nonadjacent pairs fail. The remaining 1,498 pass this test. The input generator provides the patches and the positive unrestricted cycle. Reproduce from this directory with `python3 weight_family.py 8 --json instance170.json` and `python3 rim_blocks.py instance170.json --jobs 4`. The unrestricted example admits a Hamiltonian mesh. The existence of a Hamiltonian two-pole mesh on it remains undetermined.

## Reproduction and scope

From this directory run:

```sh
python3 membranes.py membrane-fixture.json 6 7 --compare --paths
```

On the stored eight-vertex fixture this gives **24 distinct two-hit meshes**: 12 with eight tetrahedra, ten with nine, and two with ten. The membrane enumeration agrees exactly with the independent exhaustive tetrahedralization search filtered to the same pole pair. Exactly **22** of those meshes have Hamiltonian dual paths. Coordinates and predicates are exact rational arithmetic. The comparison checks the fixture; the completeness assertion for general input is the geometric argument above.

The characterization is for a fixed pair of noncofacial poles and a simplicial convex boundary. It does not classify meshes for adjacent poles, introduce arbitrary interior vertices, or assert that every unrestricted tetrahedralization is two-hit. In particular it is not a Hamiltonicity theorem: the dual still needs a separate path test, and absence of Hamiltonian paths for this pole pair says nothing by itself about other pairs or unrestricted meshes. Degenerate projected triangles and planes passing through a pole must be rejected; coplanar quadruples elsewhere need not be excluded.

Nazeeh Abdul-Hadi selected the question, the vertex-only restriction and the standard for a counterexample. OpenAI Codex developed the membrane argument, searches, geometric examples and checks.
