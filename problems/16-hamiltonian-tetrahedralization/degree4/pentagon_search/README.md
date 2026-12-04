# A pentagonal patch whose two path segments cannot keep their interfaces

A degree-five insertion can force an old Hamiltonian path to change where it crosses between a patch and its exterior, even when all three old supporting tetrahedra have the same fourth vertex $q$. The following strict integer example admits a global repair that keeps the three exterior tetrahedra, their order, and both endpoints.

| Label | Coordinates | Label | Coordinates |
|---|---|---|---|
| 0 | (0, 0, 5) | 4 | (−14, 42, 14) |
| 1 | (40, 0, 10) | q | (39, 13, 13) |
| 2 | (35, 21, 7) | x | (0, 0, 0) |
| 3 | (10, 25, 5) | h | (36, 18, 8) |

Remove $x$ to obtain the old seven-vertex convex hull. It has the following tetrahedralization in Hamiltonian path order:

```text
12qh   012q   023q   234q   034q   014q
```

All eight points are vertices of the enlarged hull and no four are coplanar. The old faces strictly visible from $x$ are exactly 012, 023 and 034. The neighbors of $x$ are the five rim vertices. Projection from $x$ to the plane $z=1$ takes $0,1,2$ to $(0,0),(4,0),(5,3)$ and $q$ to their barycenter $(3,1)$, using the first two coordinates in the plane.

Coning $x$ over the three visible triangles adds three tetrahedra. Let $U$ be their union with the three old cells supported on those triangles. The three exterior cells are $12qh,234q,014q$. In this old path the first visit to the support cells connects 12q with 23q, and the second connects 34q with 40q. A retriangulation respecting these visits must partition all the cells in $U$ into two vertex-disjoint dual paths with those prescribed ends. Even if two interfaces belong to the same tetrahedron, a singleton path is allowed.

## Exhaustive interface check

There are 142 vertex-only tetrahedralizations of the enlarged convex hull. Exactly eight contain all three exterior cells. They give exactly the possible local fillings of $U$: its complement consists of those three tetrahedra, its boundary is the ten triangles obtained by coning each rim edge to $x$ and $q$, and strict general position forces those boundary triangles to remain unsubdivided. Gluing a local filling to the complement recovers a whole-hull tetrahedralization. Conversely retaining the exterior cells leaves exactly $U$ to fill. The vertex $h$ is outside $U$ and cannot occur in a local tetrahedron. The distinction between the ambient hull and $U$ matters here. The convex hull of its seven local vertices has normalized volume 36848, whereas $U$ has volume 32630.

| First pair | Second pair | Fillings admitting both paths |
|---|---|---:|
| 12q to 23q | 34q to 40q | 0 |
| 12q to 34q | 23q to 40q | 0 |
| 12q to 40q | 23q to 34q | 1 |

The sole feasible pairing would join the two sides of the exterior cell $234q$ to the same local path, closing a separate cycle. Thus with these four interfaces required, no pairing can yield one global spanning path with the two exterior endpoints. The local obstruction is sharp about which condition fails. In the five tetrahedra around $xq$, changing just the final exterior contact from 40q to 01q gives this spanning path:

```text
12qh   12qx   23qx   234q   34qx   04qx   01qx   014q
```

Run `python3 verify.py` in this directory without optimization flags. It checks determinant signs, old and new hull incidence, both stated paths and their geometric tilings. It uses the exact rational whole-hull enumerator and filters completed tetrahedralizations by the exterior cells. For each filling and each pairing it tests every cell permutation and every nonempty split into two ordered paths. The count therefore does not depend on any particular flip sequence, pulling apex, subdivision rule, or path heuristic. This is a finite local obstruction. [Proof of enumerator completeness](../../obstruction/README.md)

## Free endpoints and unbounded exterior changes

A [ten-vertex extension](frozen.py) forces at least one original exterior cell to disappear even when both ends of the new Hamiltonian path can be chosen freely. The [separated copies](chains.md) make that cost additive for simultaneous insertions and give the exact flip distances from the placing extension and the enlarged cone.
