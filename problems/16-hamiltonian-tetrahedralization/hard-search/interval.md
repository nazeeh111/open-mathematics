# Placing can require changing the earlier Hamiltonian path

There is a convex polytope on 14 vertices in general position for which **no vertex placing order admits a Hamiltonian path in chronological order**, even with both endpoints free. On 32 vertices a stronger condition fails. Over every placing order and every Hamiltonian path in its mesh, some full-dimensional prefix fails to occupy a consecutive interval of that path. Thus an algorithm that always preserves the earlier path and adds new cells only at its two ends cannot establish universal existence.

Both polytopes have ordinary placing tetrahedralizations with Hamiltonian paths. The exact certificates have 30 cells on 14 vertices and 101 cells on 32 vertices. These examples satisfy the unrestricted problem and the proposed ordinary shelling condition. The time at which a cell is inserted constrains how an algorithm constructs a path, whereas the original problem allows any final ordering. [TOPP 29](https://topp.openproblem.net/p29) · [Vertex shelling and pulling](https://www.aporc.org/LNOR/5/ISORA2005F16.pdf)

## A geometric obstruction in two deletions

Take the six axis vertices ±5eᵢ and the eight sign choices (±2,±2,±2). The latter are tips stacked on the eight octahedron facets. For example, the triangle through (5,0,0), (0,5,0), (2,2,2) is supported by x+y+z/2=5, with every other point strictly below. Signs and coordinate permutations give all 24 boundary triangles by Euler's bound. Removing (2,2,2) exposes the triangle through the three positive axis vertices in x+y+z=5 and preserves all facets that did not use that tip. The corresponding cap consists of one forced tetrahedron.

Suppose the last vertex were v=(5,0,0). For w=(0,5,0) the plane 3x/2+y=5 contains precisely w and the two tips (2,2,±2). Every other surviving vertex is strictly below and v is strictly above. The triangle on these three points is therefore a forced visible facet after deleting v. Its cone from v has two exterior faces, each on the edge vw and one of the tips. Inside the cap this tetrahedron has at most one neighbor. The four choices w=(0,±5,0),(0,0,±5) yield four distinct such cells. A spanning path inside the final cap can have only two ends. Symmetry excludes every axis vertex from being last.

Hence a tip must be last. By symmetry take (2,2,2). For a chronological traversal the preceding path must end across that tip's base facet F. The penultimate vertex must belong to F, since an inserted vertex outside a final supporting triangle cannot see it as an opposite face. Take the penultimate vertex to be (5,0,0). The two forced end cells for w=(0,−5,0),(0,0,−5) still exist after the first deletion. Their three defining vertices and the required strictly supporting inequalities persist. Neither cell contains F, so neither can serve as the prescribed final cell. Both would have to be ends in the penultimate cap and a third, different end would be required. This contradiction exhausts both last-vertex cases. The proof uses only strict supporting inequalities and triangular facets, so it persists under sufficiently small perturbations, including perturbations to general position.

The [integer 14-vertex fixture](chronology14.json) uses axis radius 300 and tip coordinate 101 before perturbation. The same argument uses the coefficient (300−101)/101 in place of 3/2. For these supplied perturbed coordinates, direct determinant checks give the following degrees in the dual graph of the visible cap.

| Reverse deletion | Cases | Cap dual degrees |
| --- | ---: | --- |
| First deletion is an axis vertex | 6 | 1,1,1,1,3,3 |
| First deletion is a tip | 8 | 0 |
| Delete a tip, then an axis vertex of its base | 24 | 1,1,1,2,3 |

The 14-vertex result permits two-ended extension. Its [30-cell witness](chronology14-path.json) has every prefix forming an interval.

## Excluding even two-ended extension on 32 vertices

For a placing order take the first four vertices as a tetrahedron and cone over the strictly visible triangles at each later step. Call a full-dimensional prefix an interval if all its tetrahedra occupy consecutive positions in the **same final Hamiltonian path**. Requiring this for every prefix allows adding several cells on either end in one step. The newly inserted cap can be split between the two ends.

Here is an exhaustive decision procedure on uniform convex input. A reverse state records the current vertex set and the two ordered boundary facets at which the ends must lie, with either facet allowed to be unspecified. The boundary is uniquely determined by the set. The initial state has both contacts unspecified. Four remaining vertices form one tetrahedron and accommodate all inherited contacts.

For every candidate last vertex v, compute its visible base triangles in the previous hull. They depend only on that hull and v. Their dual is a tree, since they project from v to a triangulation of a convex polygon with no extra vertices. See the [cap geometry proof](../degree4/low-degree.md). A final path containing the preceding mesh as an interval leaves either one cap path on one side or two vertex-disjoint cap paths, one on each side. In the latter case their union omits exactly one tree edge. Conversely, cutting each tree edge in turn and keeping both components when they are paths enumerates every such partition. Try both assignments to ends and every orientation, including singletons. Also try the whole cap as one path at either end.

For a nonempty cap run, its outer cell must meet the prescribed end facet on that side if there is one. This facet must contain v. Its innermost cell supplies its opposite base triangle as the required contact on the previous hull. For an empty run the existing contact passes unchanged to the predecessor and must avoid v. These conditions are sufficient: concatenate the left run, a predecessor path realizing the two contacts, and the right run. The identified interfaces are shared triangular faces and the cap runs together cover precisely the new cells. They are necessary by reading any interval-preserving path backwards. Induction proves that failure at the initial state excludes **every** placing order and **every** possible path satisfying the interval condition.

For the [32-vertex integer realization](interval32.json), the exact search exhausts 3,917 states and rejects the initial state. An independent implementation recomputes every subhull from supporting triples and enumerates all simple cap walks with disjoint complementary vertex sets. It returns the same decision and state count. In contrast the [101-cell placing certificate](interval32-path.json) gives a Hamiltonian path on the same coordinates. Its integer geometry check covers all 5,050 cell pairs, 100 consecutive face adjacencies and 60 exterior facets.

## Inputs and replay

The 32-point base uses the twelve cyclic permutations of (0,±1,±2) with independent signs. Multiply the base coordinates by 300 and add one tip per triangular facet at 101 times the sum of its three unscaled vertices. The 14-point base uses the six signed coordinate units by the same recipe. For either construction multiply each resulting point by 10¹² and add (j,j²,j³) to point j with the zero-based labels in the fixtures. The checkers use the supplied coordinates and verify uniformity independently of the recipe.

Run from this directory with Python 3.10 or later and assertions enabled.

```sh
python3 cap_order.py chronology14.json
python3 interval_order.py chronology14.json --save replay14.json
cmp replay14.json chronology14-path.json
python3 interval_order.py interval32.json
python3 check_interval.py interval32.json chronology14.json
python3 placing.py interval32.json interval32-path.json
python3 verify.py chronology14.json chronology14-path.json
python3 verify.py interval32.json interval32-path.json
```

The [Lean 4.19 audit](../lean/CapObstruction14.lean) recomputes the 1,001 nonzero quadruple determinants, 24 strictly supporting facets, and all entries of the 14-vertex deletion table directly from the coordinates. Six kernel theorems report no axioms. The geometric implication from that table is given above. The 32-vertex exhaustive decision and the unrestricted conjecture remain outside the Lean proof.

Nazeeh Abdul-Hadi chose the vertex-only problem and specified the requirement to quantify over all tetrahedralizations. OpenAI Codex developed the constructions, proofs, searches, and formal audit. This is a partial research result concerning two restrictions on how paths can grow.
