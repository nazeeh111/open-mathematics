# Two interior spokes can prevent Hamiltonian descent at a stacked tip

A regular Hamiltonian vertex tetrahedralization of a nine-vertex simplicial convex polytope has a degree-three tip $x$ with just two interior mesh edges incident to it. Delete $x$, keeping all tetrahedra avoiding it. The retained cells admit exactly two completions, and **neither completion has a Hamiltonian dual path**. Dropping one specified retained cell suffices to recover such a path. The input realization is in general position.

## Realization and starting path

| Label | Coordinates | Label | Coordinates |
| --- | --- | --- | --- |
| 0 | $(-8,0,0)$ | 1 | $(8,0,0)$ |
| 2 | $(0,2,10)$ | 3 | $(0,10,0)$ |
| 4 | $(0,2,-10)$ | 5 | $(-3,4,3)$ |
| 6 | $(-4,4,-4)$ | 7 | $(5,0,-5)$ |
| $x=8$ | $(-1,1,6)$ | | |

The first five points form a bipyramid with common triangle $013$ and tips 2,4. Add 5 beyond facet $023$ alone, then 6 beyond $034$ alone. Add 7 beyond the adjacent facets $014,134$, and use $0147,1347$ to fill that added region. This gives the eight-vertex hull $Q$. The last point $8$ stacks on the true triangular facet $012$ of $Q$ alone. The [checker](hamiltonian-deletion.py) verifies all 126 four-point determinants are nonzero and computes the strict supporting triangles at each insertion.

On the resulting nine-point hull $P$ take these tetrahedra in the displayed path order:

```text
0346  0348  0148  0147  1347  1348  1238  0238  0235
```

Consecutive cells share triangles. The star of 8 uses vertices 0 through 4, with only the spokes to 3 and 4 internal. The four retained tetrahedra outside this star are $0235,0346,0147,1347$. The checker verifies the geometric tiling by exact affine circuits and normalized volume. The integer heights $(0,0,0,0,0,4,4,4,-1)$ give a strict regular lift. For each tetrahedron and each off-cell vertex the lifted height exceeds its barycentric interpolation, with minimum gap 640 after multiplication by the absolute determinant of the respective tetrahedron.

## The two obstructions

With the four exterior tetrahedra fixed, the region left in $Q$ is exactly the original convex bipyramid on labels 0 through 4. All exterior vertices are outside it. A general-position convex triangular bipyramid has just two vertex tetrahedralizations: the pair meeting on its equatorial triangle or the triple around the edge joining its tips. Equivalently, these are the two sides of its five-point affine circuit.

* For the pair $0123,0134$, the tetrahedra $0235,0346$ are leaves at their unique contacts $023,034$. Both must be path endpoints. Cells $0147$ and $1347$ each have only two neighbors: each other and $0134$. Since neither can be an endpoint, their forced contacts use a closed three-cycle.
* For the triple $0124,0234,1234$, the same two leaves now meet the same cell $0234$. Visiting both leaves forces the whole path to be $0235,0234,0346$, omitting the other cells.

The obstruction permits freely chosen endpoints and arbitrary changes to the cavity. Keeping just three of the four old exterior tetrahedra permits this Hamiltonian mesh of $Q$, dropping only $0346$:

```text
0146  0147  1347  1346  0136  0123  0235
```

Thus exactly one retained cell must change. Regularity explains why geometric descent is possible: the strictly lower supports of the tip-free cells survive removal of the lifted tip. The counterexample concerns the path requirement. The [seven-point twisted-prism example](schoenhardt-deletion.md) instead has no geometric completion of its three tip-free cells.

## The one-spoke threshold and finite checks

For a tip stacked on a triangle $ABC$ with zero interior mesh spokes, its only cell is $xABC$, a dual leaf. Removing the leaf from a spanning path leaves a spanning path of $Q$. With one interior spoke $xy$, the link of $x$ is a triangulation of its triangular vertex figure with three boundary vertices and one interior vertex. Its three cells form the cycle about $xy$. The segment $xy$ crosses the full triangular section $ABC$ in its relative interior, so flipping the three cells to $xABC, yABC$ and deleting the first gives a geometric filling preserving all tip-free cells. The original three-cell group had at most three external contacts. A spanning path has at most one internal visit to that group, since two internal visits would need four distinct exterior edges. Discard duplicate terminal visits and replace the retained visit by the single cell $yABC$, which owns all surviving exterior contacts. This gives a Hamiltonian path on $Q$. Consequently two is the smallest possible number of interior spokes in a failure of this form.

Run `python3 descent/hamiltonian-deletion.py` from the problem folder. The [exact enumerator](../obstruction/README.md) finds 934 vertex tetrahedralizations of $P$. The eight-point deletion hull has 138, of which 130 are Hamiltonian. Among the full Hamiltonian inputs with precisely two interior tip spokes, 179 admit Hamiltonian descent keeping every tip-free tetrahedron and four do not. All 124 Hamiltonian zero-spoke inputs and all 130 Hamiltonian one-spoke inputs admit that descent.

## A cyclic input with two path-only completions

Keep labels 0–4, set $5=(-5,5,-1)$ beyond $023,034$, put $6=(5,0,-5)$ beyond $014,134$, and stack $x=7=(-1,1,6)$ on $012$. All four-point determinants are nonzero. The following regular mesh has a Hamiltonian cycle in the indicated order, including the last-to-first contact. Heights $(0,0,0,0,0,4,4,-1)$ have minimum determinant-weighted support gap 640.

```text
0235  0237  1237  1347  1346  0146  0147  0347  0345
```

The interior tip spokes are $73,74$. Deleting 7 keeps the two exterior pairs $0235,0345$ and $0146,1346$. The two-cell and three-cell bipyramid fillings are again the only completions. In the two-cell filling both ends of the second pair attach to $0134$; in the three-cell filling both ends of the first pair attach to $0234$. The two nodes of the indicated exterior pair have degree two, so any spanning cycle would close prematurely at that common host. **Both completions do have Hamiltonian paths**: the orders are $0345,0235,0123,0134,0146,1346$ and $0235,0345,0234,0124,0146,1346,1234$. The checker finds that 15 of the 25 deletion-hull triangulations have a Hamiltonian cycle, and each drops at least two exterior cells. Two suffice, for instance in cyclic order $0123,0136,0346,0345,0235$.

Nazeeh Abdul-Hadi specified that exclusions must range over every admissible filling. OpenAI Codex developed the bipyramid construction, found the integer realization and certified the lifting, paths and finite counts. Both convex hulls admit Hamiltonian vertex meshes. The universal existence question remains open.
