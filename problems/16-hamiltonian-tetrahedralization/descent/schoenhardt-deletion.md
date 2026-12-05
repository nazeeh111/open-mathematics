# Deleting a degree-three tip can leave a nonextendable set of tetrahedra

There is a seven-vertex simplicial convex polytope in general position with a Hamiltonian vertex mesh $T$ and a degree-three tip $x$ such that **no tetrahedralization of the remaining convex hull contains all the cells of $T$ that avoid $x$**. Even their three interior edges alone cannot be retained together. Every pair of these cells extends to a Hamiltonian mesh respecting the tip's triangular section.

This is the twisted-prism obstruction used by Schönhardt, embedded as a cavity inside a convex hull. The obstruction concerns a specified partial mesh left behind by deletion. All 26 tetrahedralizations of the full convex hull in this example have Hamiltonian paths. [Schönhardt, *Über die Zerlegung von Dreieckspolyedern in Tetraeder* (1928)](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Schonhar.pdf)

## Coordinates and the specified mesh

| Label | Coordinates | Label | Coordinates |
| --- | --- | --- | --- |
| 0 | $(8,0,0)$ | 3 | $(8,-2,4)$ |
| 1 | $(-4,4,0)$ | 4 | $(-1,5,4)$ |
| 2 | $(-4,-4,0)$ | 5 | $(-7,-3,4)$ |
| $x=6$ | $(0,0,-1)$ | | |

The six points on the two horizontal planes have eight strict supporting triangles, in label notation $012,014,023,034,125,145,235,345$. They form an octahedron. On adding $x$ only $012$ disappears and $016,126,026$ appear. Thus $x$ stacks exactly on $F=012$. The plane $z=0$ cuts the seven-point hull in $F$ and the cap on the lower side is the tetrahedron $0126$. A mesh respecting $F$ consists precisely of that cell and a tetrahedralization of the six-point hull. All 35 four-point determinants are nonzero.

The following is $T$ in Hamiltonian order. Its cells avoiding 6 are the three horns $0134,1245,0235$.

```text
0134  0136  0356  3456  1346  1246  1245  2456  0256  0235
```

Successive cells share three labels. Their six-times-volumes are $192,152,2,570,2,152,192,2,152,192$, summing to the normalized hull volume 1608. The [exact checker](schoenhardt-deletion.py) also tests every cell pair for proper common-face intersection by the signs of affine circuits. Nonoverlap and volume equality certify that they fill the hull.

## Why retaining the horns is impossible

The top triangle $345$ must have a tetrahedral owner in any mesh after deletion. Its fourth vertex must be 0, 1 or 2. Each choice takes a true boundary triangle already owned by one of the stipulated horns.

| Proposed owner of $345$ | Already occupied hull facet | Its horn |
| --- | --- | --- |
| $0345$ | $034$ | $0134$ |
| $1345$ | $145$ | $1245$ |
| $2345$ | $235$ | $0235$ |

Distinct tetrahedra cannot own the same boundary facet, so every proposed owner is excluded. This argument applies to every tetrahedralization, independently of its flip history or path.

For the stronger edge obstruction, the horns contain the three octahedral diagonals $13,24,05$. In the ordered candidate $0345$, vertex 1 has barycentric coordinates $(1,-20/19,12/19,8/19)$. Thus a point sufficiently close to 3 on the open segment from 3 toward 1 has strictly positive coordinates in $0345$. Keeping edge $13$ rules out this candidate. Under cyclic shift $0\to1\to2\to0$ and $3\to4\to5\to3$, the same signs exclude $1345$ by edge $24$ and $2345$ by edge $05$. The checker verifies all three affine coordinate tuples.

The minimum loss is exactly one horn. For example, dropping $0235$ permits this Hamiltonian order, retaining $F$ and both other horns:

```text
0126  0123  0134  1234  1245  2345
```

The normalized volumes sum to 1608. The cyclically equivalent choices give a completion for each of the other two pairs. All support, intersection and nonextension statements persist under sufficiently small perturbations because the configuration has no coplanar quadruple.

## Enumeration and minimality

Run `python3 descent/schoenhardt-deletion.py` from the problem folder. The checker enumerates all compatible face-to-face tilings using the [exact circuit and face-completion algorithm](../obstruction/README.md). It obtains six tetrahedralizations of the six-point hull and 26 of the seven-point hull. Exactly six full meshes respect $F$. Three retain two horns and three retain one. The displayed $T$ is the unique full mesh whose entire tip-free tetrahedron set fails to extend after deletion.

Seven is the minimum number of vertices for this nonextension phenomenon under general position when the remaining hull is three-dimensional. With four remaining vertices the only possible cell is their tetrahedron. Five remaining extreme vertices have a unique affine circuit, with positive and negative supports of sizes two and three. Its two circuit triangulations partition the five possible tetrahedra according to which signed vertex is omitted. Cells from opposite sides are incompatible: each contains one full sign support, and the relative interiors of the two sign-support hulls meet outside their common simplex. Thus any pairwise compatible partial collection lies in one of the two triangulations. The tip-free collection of a starting mesh is always pairwise compatible.

## Regularity and deletion

Exactly 25 of the 26 meshes are regular. By increasing size their counts are 3 on five cells, 6 on six, 7 on seven, 6 on eight and 3 on nine. The unique ten-cell mesh $T$ is both the sole nonregular mesh and the sole mesh with nonextendable tip-free cells. In general, regularity implies extendability under deletion: deleting a lifted vertex preserves strict lower support at every tetrahedron avoiding it. A sufficiently small generic perturbation of the remaining heights preserves those strict supports and triangulates the rest. The converse here follows from the census.

For an elementary certificate against $T$, subtract an affine height function so that $h_0=h_1=h_2=h_3=0$. Strict lower support for horns $0134,0235,1245$ at off-cell vertices $5,4,3$ would require the three quantities $3h_4+2h_5$, $2h_4-5h_5$, and $-5h_4+3h_5$ all to be positive. Their sum is zero.

For each full mesh the checker obtains all off-cell inequalities $r\cdot h>0$ in $h=(h_4,h_5,h_6)$ by barycentric interpolation. It scales to $r\cdot h\ge1$ and tests triple intersections of the equality planes by integer determinants. The normals span dimension three because the three off-cell gaps of any fixed tetrahedron determine a lifting modulo affine functions. If a point is feasible but its tight normals have rank below three, choose a direction orthogonal to them which decreases some other constraint. Moving to the first newly tight constraint raises the rank. Repetition gives a feasible triple intersection. Every positive result yields integer heights with all support gaps strictly positive.

Nazeeh Abdul-Hadi required exclusion over all admissible tetrahedralizations for a geometric obstruction. OpenAI Codex constructed the integer cap, found both path witnesses and checked the two complete finite enumerations. The exclusion proved here applies to retaining the specified cells or edges after deletion. The unrestricted existence problem remains open.
