# Two degree-four interior points can resist simultaneous Hamiltonian removal

There is a convex general-position eight-vertex hull $Q$ and a tetrahedral mesh using its vertices and two interior Steiner points $s,t$, each of degree four, with a Hamiltonian dual cycle. Each of $s,t$ can separately be removed while keeping every cell avoiding that point and preserving a Hamiltonian path. **Removing both, with every cell avoiding both fixed, admits no Hamiltonian path.** Degree four is the minimum possible for an interior Steiner point, since its link is a triangulated sphere. A vertex-only Hamiltonian mesh on this hull can be obtained by dropping just one of the six fixed cells.

## The eight-vertex hull

| Label | Coordinates | Label | Coordinates |
| --- | --- | --- | --- |
| 0 | $(12,0,0)$ | 1 | $(-4,12,-4)$ |
| 2 | $(-12,0,0)$ | 3 | $(-4,-16,0)$ |
| $p=4$ | $(0,-4,12)$ | $q=5$ | $(0,-4,-12)$ |
| $w=6$ | $(4,7,-2)$ | $z=7$ | $(-9,-8,-1)$ |
| $s=8$ | $(2,1,-1)$ | $t=9$ | $(-5,-7,1)$ |

The first six points form an octahedron with cyclic rim 0123 and poles 4,5. Start with the four sectors about edge 45. Add 6 beyond exactly the two facets 014 and 015 and cone to them. Add 7 beyond exactly 234 and 235 and cone to those. This supplies a vertex-only mesh $B$ of $Q$. Two opposite sectors $U=0145$, $V=2345$ meet only along 45. The six other tetrahedra are $1245,0345,0146,0156,2347,2357$.

Place 8 in the relative interior of $U$ and 9 in the relative interior of $V$. Replace each of those two tetrahedra by its four cones on its boundary faces from its own new interior point. Each Steiner point has exactly four neighbors. The boundary dual of each replacement within its group is a four-clique, with one distinct owner for each old exterior contact.

The dual of $B$ is Eulerian: $U,V$ have degree four, their two remaining rim-sector neighbors and the four added cells all have degree two. Along an Euler tour, the two visits to each degree-four node pair its four distinct contacts. Replace each visit by the two corresponding adjacent nodes of its four-clique. This yields the following spanning cycle, including its last-to-first adjacency:

```text
0146  0156  0158  0458  0345  3459  2349  2347  2357  2359  2459  1245  1458  0148
```

## Removal and the exact retention cost

Deleting only 8 restores $U$ and gives the first path below. Deleting only 9 restores $V$ and gives the second.

```text
0146  0156  0145  0345  3459  2349  2347  2357  2359  2459  1245
0345  0458  0148  0146  0156  0158  1458  1245  2345  2347  2357
```

Deleting both must restore exactly $B$ if the six fixed cells stay. The two remaining adjustable regions $U,V$ have disjoint interiors meeting only along their boundary edge 45. An open tetrahedron remaining inside their union lies entirely in one region. Each region contains only its original four available vertices, by extremality of all eight hull vertices. Consequently each must itself be a single cell.

Deleting the two nodes $U,V$ from the dual of $B$ leaves four components: the singletons $1245,0345$ and the two separate pairs $0146,0156$ and $2347,2357$. Deleting two vertices from a spanning path produces at most three components, so $B$ has no such path. In the vertex-only hull the following path retains all six fixed cells except $1245$:

```text
0124  0146  0156  0125  0245  0345  2345  2347  2357
```

## A single Steiner point when the input has a path

The cycle hypothesis of the [one-point removal theorem](steiner-deletion.md) also matters. Start from tetrahedron $U=0123$, stack 4 beyond facet 012, stack 5 beyond 013, and insert 6 beyond the two facets 023 and 123. The old cells are $U,0124,0135,0236,1236$. Removing $U$ from their dual leaves three components, hence this mesh has no Hamiltonian path. Subdivide $U$ at one interior point 7 of degree four. The resulting eight cells have the spanning path

```text
0124  0127  0237  0236  1236  1237  0137  0135
```

The four exterior cells are forced when removing 7 under the retention condition, and their complement can only be $U$. The exact integer coordinates in the checker give a general-position realization. That hull also admits a vertex-only Hamiltonian mesh when the exterior cells may be changed.

Run [two-steiner.py](two-steiner.py) with standard-library Python 3.10 or later. It checks the supporting planes, strict interior placements, affine-circuit compatibility including singleton sign supports for the Steiner points, normalized-volume equality and the given path and cycle witnesses. Complete enumeration finds 132 vertex tetrahedralizations of the first hull; exactly one retains the six fixed cells. These examples address preservation of the exterior under Steiner deletion. The unrestricted existence question remains open.

Nazeeh Abdul-Hadi specified the vertex-only existence question and required conclusions quantifying over admissible meshes. OpenAI Codex developed the examples and their exact checks.
