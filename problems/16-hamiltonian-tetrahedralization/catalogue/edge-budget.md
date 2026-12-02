# A necessary boundary test for four interior edges

Let $S$ be the boundary complex of a simplicial convex 3-polytope and let
$G$ be its edge graph. If some vertex tetrahedralization has at most $k$
interior edges, then one can add at most $k$ pairs to $G$ so that every
boundary triangle belongs to a four-clique. Indeed its unique incident
tetrahedron supplies the fourth vertex. The same condition is necessary
for the mod-two chain consisting of all boundary triangles to bound a
simplicial 3-chain in the clique complex of the augmented graph. Its
coefficient on each boundary triangle has to be odd, so at least one
tetrahedron must contain that triangle.

The chain condition gives a reduction through stackings. Suppose a new
vertex $x$ is stacked on the boundary triangle $abc$ of $S$. Map $x$ to
$a$ and fix the old vertices. Each edge of the new boundary maps to a
vertex or to an old boundary edge, and each added pair maps to at most
one pair. We obtain a simplicial map between the two augmented clique
complexes. On mod-two chains it sends the new boundary to the old one,
since $xbc$ maps to $abc$ and $xab,xca$ collapse. Thus if the new sphere
bounds after adding at most $k$ pairs, the old sphere bounds after adding
at most $k$ pairs. Iterating, failure of the four-clique cover test on a
core excludes meshes with at most $k$ interior edges throughout its
stacking descendants, in every convex realization.

## Exact finite computation

At budget four, **zero** of the six order-38 records pass, zero of the
37 order-40 records pass, and zero of the 277 order-42 records pass.
Consequently every simplicial convex 3-polytope whose reduced boundary
has at most 42 triangles (23 primal vertices) and which has a mesh
with at most four interior edges has a Hamiltonian boundary dual.

The verifier reads the [same catalogue inputs and SHA-256
digests](README.md#reproduce-the-calculation) as the facial-deletion
calculation. It walks the faces of each cubic rotation system and, for
each cubic vertex, takes the three incident faces as a triangular facet
of the primal sphere. For a facet $F$ and a possible fourth vertex $x$,
let $M(F,x)$ consist of the missing edges from $x$ to the three members
of $F$. Starting with no extra edges chosen, pick an uncovered facet and
branch over all choices of fourth vertex, adding $M(F,x)$ each time.
Discard a branch once its union exceeds the budget. Each surviving step
adds an edge, so the search terminates. Any feasible completed edge set
contains one of the tried choices at each branch, proving completeness.
The output counts those records admitting a cover.

```sh
curl -fsSLO 'https://users.cecs.anu.edu.au/~bdm/data/nonham{38,40,42}m4.pc'
python3 edge_budget.py . 4 38 40 42
python3 edge_budget.py . 5 38 40 42
```

The budget-five replay also returns zero at all three orders. Consequently the same exclusion holds for a five-edge mesh when its boundary reduces to at most 42 triangles. The general rank-five strip bound is 56 triangles.

For a cubic polyhedral graph, contracting a facial triangle with distinct
external neighbors preserves the existence of a Hamiltonian cycle in
both directions. A spanning cycle uses precisely two edges of the cut
and traverses the triangle in one path, and conversely the cycle's two
incident edges specify a path through the expanded triangle. In the
primal this is removal of a stacked degree-three vertex. The tetrahedral
base case has a Hamiltonian boundary dual. Thus, whenever the tested
non-Hamiltonian minimum-face-size-four cores in the catalogue exhaust
the possible reduced orders, a simplicial polytope in that range having
a four-interior-edge mesh must have a Hamiltonian boundary dual. This
also holds for every stacking descendant of such a polytope with a
four-interior-edge mesh, even if its own order exceeds that range.

The catalogue completeness is external. These tests concern the
boundary dual and mesh size. A failure for a given budget leaves open
the existence of larger Hamiltonian meshes.
