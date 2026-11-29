# A direct search on the 84-vertex realization

The [coordinate file](../hard-instance/polytope.json) has a vertex-only tetrahedralization with 313 tetrahedra in the explicit Hamiltonian order in [path.json](path.json). This gives a second, independently generated witness alongside the [157-cell cycle](../gluing/cycle.json). The certificate concerns this realization. The associated combinatorial type and the obstruction to pulling are documented in the [instance folder](../hard-instance/).

## Verify the certificate

Run from this directory using Python 3 and its standard library.

```sh
python3 verify.py ../hard-instance/polytope.json path.json
python3 verify.py ../hard-instance/polytope.json ../gluing/cycle.json --cycle
```

The first check covers 313 tetrahedra, 48,828 pairwise intersections and 312 path adjacencies. The second checks 157 tetrahedra, 12,246 pairwise intersections, 156 path adjacencies and the closing adjacency. Both give 164 triangular boundary facets and six times hull volume 220058532895410620124362391685.

The checker treats the coordinates and ordered cells as inputs. Its checks use integer determinants and integer comparisons throughout.

1. Every claimed hull facet has a plane with all other vertices strictly on one side. Each input vertex occurs in such a facet and is therefore extreme. The count is $2n-4$, the maximum number of facets for a convex 3-polytope with $n$ vertices, by Euler's formula and the minimum facet size three. These are consequently all hull facets.
2. Every cell is nondegenerate and uses four original vertices. For each pair of cells the checker proves that their intersection is exactly the convex hull of their shared vertices, allowing the empty intersection. A facet plane frequently separates their exclusive vertices directly. Otherwise the checker intersects each of the six edges of each tetrahedron with the other's four closed halfspaces. It checks that every surviving subsegment lies in the common simplex. This edge test suffices: at an extreme point of the intersection there are three linearly independent active facet planes. At least two come from the same tetrahedron, placing the extreme point on one of its edges. The complete intersection is the convex hull of its extreme points.
3. Every boundary triangle occurs once and every internal triangle twice. The tetrahedra all lie inside the hull. Their volumes sum to the hull volume as obtained by coning all facets to the first hull vertex, using zero for incident facets. Their interiors are disjoint by step 2. Their union is closed, so any omitted hull point would leave a relative neighborhood of positive three-dimensional volume uncovered. This proves coverage.
4. Consecutive tetrahedra share three vertices and hence a triangular face. Each tetrahedron occurs exactly once. The optional cycle check also requires the last and first tetrahedra to share three vertices.

## Regenerate the direct witness

The finder uses Python's standard library and the `z3-solver` package, version 4.15.3.0 for the registered run. With that package installed:

```sh
python3 search.py ../hard-instance/polytope.json replay.json --seed 1 --trials 1 --seconds 30
python3 verify.py ../hard-instance/polytope.json replay.json
```

A shuffled vertex order initializes a placing triangulation. Each insertion cones over the strictly visible current boundary triangles. The finder applies convex 2-to-3 flips to remove dual leaves and then tries extra flips. For each flip it tests the crossing of the two opposite vertices' segment with the relative interior of the common face. It adjoins a temporary graph vertex adjacent to all dual vertices and searches for a Hamiltonian cycle. Z3 chooses a degree-two subgraph, and any disconnected component adds a cut forcing at least one edge to leave that component on the next iteration. Removing the temporary graph vertex from a connected solution gives the required path. This extra graph vertex represents an endpoint-selection device and adds no point to the polytope.

Seed 1 produced the saved certificate, with SHA-256 `510836c73216727b005fe8e44c5d146aa1e0ca35a69b10fbd5c3385d17b10f4a`, in two reproductions. The exact verifier accepts positive certificates independently of the search, its seed, or its SAT solver. A search timeout or unsuccessful trial has no negative implication.
