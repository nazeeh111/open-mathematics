# Vertex prefixes and Hamiltonian tetrahedralizations of stacked three-polytopes

[Article](../prefix-loss.pdf) · [LaTeX source](../prefix-loss.tex) · [Source archive](../prefix-loss-arxiv.tar.gz)

Compare a mesh of a prefix hull with a final mesh and a path through it. Count the earlier tetrahedra that disappear and the runs of new tetrahedra in the path. On stacked three-polytopes the worst possible minimum of the largest sum over the prefixes has order $\log n$. The lower bound chooses a prefix from the vertex order alone. The upper bound changes only one old cell at a time.

For placing, when no old cell is lost, any final traversal of the lower-bound examples scatters some prefix over a growing number of intervals. The theorem leaves the existence of such placing traversals undecided. It also leaves [TOPP 29](https://topp.openproblem.net/p29) open.

## Exact checks

Run the standard-library program from this folder with Python 3.10 or later and assertions enabled.

```sh
python3 -B check.py
python3 -B independent.py
```

The first program needs no input files. Neither program writes files. It builds the first two depths on a tetrahedron centered at the origin. A third test starts with a square pyramid whose base is triangulated by one diagonal. At depth one it adds a patch on each triangular side while preserving the square base.

| Initial body | Depth | Sites | Separations | Final cells | Maximum pending triangles | Maximum earlier cells lost | Maximum runs of new cells |
|---|---:|---:|---:|---:|---:|---:|---:|
| Tetrahedron | 1 | 44 | 12 | 81 | 6 | 5 | 4 |
| Tetrahedron | 2 | 404 | 120 | 801 | 10 | 9 | 6 |
| Square pyramid | 1 | 45 | 12 | 82 | 6 | 4 | 3 |

To reproduce these examples, the four rounds in the first patch multiply each current facet centroid by $1+1000^{-j}$ for $j=1,2,3,4$. The second depth uses $j=5,6,7,8$. The tetrahedron examples use the integer displacement in Section 6 after clearing denominators. General position follows by reduction modulo $2^{128}$, since the four different indices give a nonzero Vandermonde determinant of smaller absolute value. The pyramid has no displacement. These choices serve only the finite tests. The proof at arbitrary depth allows successively smaller strict stackings.

The checker verifies the stacking inequalities in the depth-first order, every required separating plane and every triangular section. For the local changes it tests strict piercing, volume, face incidence and the resulting traversal at each step. For the completed meshes it compares the full boundary and volume with the incremental hull. It also certifies all cell intersections at depth one by separating planes. Each weak separation restricts any intersection to the exposed faces on both tetrahedra. Intersecting those faces until one reduces to the common face proves the required equality. The two depth-one counts are 3,240 and 3,321 pairs.

A separate calculation tests every subset of the complete binary trees of heights one through three. It checks the inequality between the two kinds of cut edges in Section 4 and independently computes the minimum cutwidth by trying every last vertex of each subset. The cutwidths are 1, 2 and 3.

The [independent reader](independent.py) takes the insertion sequences and final traversals in [paths.txt](paths.txt). Each row is a JSON object. It reconstructs the points with homogeneous integer coordinates, then scans each order backwards. For every last inserted vertex it finds three consecutive cells, checks the piercing and volume tests, and recovers the preceding traversal by shrinking their block. It verifies all 480 reverse steps and reproduces the table. Forward checks of the support signs, triangular sections and corner separations use the same integer coordinates.

Section 5 gives a further bound using only the final mesh, counting new cells whose interiors meet the interior of the prefix hull. A matching upper bound for that variant is left open.
