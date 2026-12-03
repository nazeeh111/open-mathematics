# Specializing a Hamiltonian cycle across a single flat facet

**Theorem.** Let a vertex-only tetrahedralization of a sufficiently small uniform perturbation of a convex 3-polytope have a Hamiltonian cycle in its cell dual. Suppose all tetrahedra that flatten at the target lie in its supporting facets. Let $c$ count the triangular faces of the perturbed mesh shared by a flattening cell and a surviving cell. If $c\le 3$, the surviving tetrahedra have a Hamiltonian path. In particular this holds when only one facet has flattening cells and that facet has at most five vertices. Other facets of the polytope may have arbitrary sizes. The bounds of three contacts and five facet vertices are both sharp for this conclusion about the surviving mesh.

**Proof.** The [specialization theorem](README.md) gives a face-to-face tetrahedralization of the target after deleting the flat cells. If there are no flat cells the cycle survives. Otherwise its edges cross the cut between the nonempty surviving and flat sets a positive even number $2k$ of times. Every crossing uses a distinct triangular interface; thus $2k\le c$. Cutting out the flat cells leaves $k$ disjoint intervals of consecutive surviving cells, possibly singletons, covering the entire surviving mesh. Consecutive cells in an interval still share their original nondegenerate triangular face. For $c\le3$ there is exactly one interval.

An interface triangle on a target facet $Q$ survives as a boundary triangle of the genuine mesh and has just one inward tetrahedron. Each of the $m-2$ triangles of its triangulation, where $m$ is the number of corners of $Q$, can occur in at most one such interface. When only this facet has flat cells, $c\le m-2$. This proof also gives a bound of $\lfloor c/2\rfloor$ on the number of paths in the surviving path cover when some cells flatten.

## Four contacts on a hexagon

Here is an integer-coordinate target, with labels in order. The first six points bound the hexagon in the plane $z=0$.

| Label | Point |
|---|---|
| 0 | $(0,0,0)$ |
| 1 | $(50,-1,0)$ |
| 2 | $(100,0,0)$ |
| 3 | $(51,51,0)$ |
| 4 | $(0,100,0)$ |
| 5 | $(-1,50,0)$ |
| 6 | $(67,66,100)$ |
| 7 | $(-34,67,101)$ |
| 8 | $(66,-35,103)$ |

Add $t h_i/1000$ to the height of point $i$, with
$h=(54,-63,-61,-37,88,31,0,0,0)$ and $0<t\le 1$. Write each cell by its four labels. In cyclic order the nearby tetrahedra are

$$
0246,\ 2346,\ 2345,\ 1235,\ 0125,\ 0128,\ 0268,\ 0678,\ 0467,\ 0457,\ 0245.
$$

All quadruple determinants are affine in $t$, since only the height column varies. At $t=0$ precisely the quadruples on the hexagon have zero determinant. At $t=1$ every determinant is nonzero and each formerly strict sign is unchanged. Hence the configurations for $0<t\le1$ have identical orientation signs. In a uniform configuration the signs of the five-point circuit coefficients are the alternating signs of its four-point minors. Thus both tetrahedron compatibility and the strictly supported boundary faces are the same throughout this interval. The listed cycle is a tetrahedralization at $t=1$ by exact pairwise intersection, boundary and volume checks. At every positive $t$ it has the same common-face intersections and boundary. Equivalently its consistently oriented cell boundaries cancel in pairs on the same interior triangles; the signed volume sum agrees with the hull volume, giving coverage.

Exactly the four cells $2345,1235,0125,0245$ flatten. Their four interfaces with surviving cells are $234,012,045,024$. The surviving dual consists of a four-cycle on $0246,0268,0678,0467$ in that order, with leaves $2346,0128,0457$ attached to the first, second and fourth cycle vertices respectively. A Hamiltonian path would have to end at each of the three leaves.

The same target has a different tetrahedralization with the following Hamiltonian path:

$$
0126,\ 0236,\ 0346,\ 0456,\ 4567,\ 0567,\ 0167,\ 0178,\ 1678,\ 1268.
$$

This example excludes direct cell deletion as a general reduction from the simplicial case even when the nearby traversal is a cycle and only one supporting facet degenerates.

## Reproduction and scope

Run `python3 specialization/flat-collapse.py` from the problem folder. The [checker](flat-collapse.py) verifies all 126 quadruple signs, the strict nearby hull and cyclic mesh, the hexagonal target facet, all pairwise common-face intersections and coverage for both target meshes, the four interfaces, and the leaf obstruction. It uses the repository's affine-circuit and integer-determinant verification routines.

Nazeeh Abdul-Hadi selected the universal vertex-only existence problem and its all-mesh counterexample criterion. OpenAI Codex derived the contact bound and constructed and checked the nine-vertex specialization. These are partial results outside the Lean verification.

Lean 4.19 verifies the cyclic cut argument in [FlatCycleCut.lean](../lean/FlatCycleCut.lean). Starting from the spanning cyclic order, it proves the surviving labels have one nonempty spanning path when both classes occur, at most three adjacencies cross between them and each survivor-to-survivor adjacency survives. Identification of these adjacencies with geometric face contacts and the bound by the facet size remain written proofs.
