# One strict flip through a stacked octahedral disk

Take an octahedron with opposite pairs $a,A$; $b,B$; $c,C$. Stack $x,y,z,k$ on $Abc,aBc,abC,ABC$, respectively. Use $abc$ as a triangular attachment face. The other fifteen facets form a disk. Suppose this disk occurs on a convex simplicial hull, with $abc$ a full separating section, or take the stacked octahedron itself. The disk together with its cap $abc$ bounds a convex subpolytope: the three boundary edges of the separating triangle constrain its plane section to that triangle.

**For any two distinct sides of the cap, a pull from a specified stacking tip can be repaired by one strict forward flip to give a single path through the disk cells joining those sides.** Permute the three opposite pairs to name the sides $ac,bc$ and use the tip $z$ over $abC$. The original twelve disk tetrahedra are the cones from $z$ to the disk triangles missing $z$. The required entry and exit faces are $acz,bcz$. After the repair the path has thirteen cells. When the exterior of the disk is already traversed before and after that visit, replace the disk visit by this path; all exterior tetrahedra are retained. The assertion requires only strict facet supports of the specified simplicial type. Other quadruples may be coplanar.

## Strictness and routing

The simple vertex $k$ is adjacent only to $A,B,C$. Across sides $BC,AC,AB$ respectively, the neighbors of its incident facets have third vertices $a,b,c$. The old pull at $z$ has, in each case, one tetrahedron over each of the two incident boundary facets. The [degree-three exit lemma](../descent/degree-three-exits.md) guarantees that for at least one row below the axis meets the relative interior of the seam, giving a strict forward flip. It applies here because $a,b,c$ are distinct, the relevant boundary facets are true triangles, and $z$ lies on none of them.

| Axis | Seam | Old cells |
|---|---|---|
| $ak$ | $BCz$ | $aBCz,kBCz$ |
| $bk$ | $ACz$ | $bACz,kACz$ |
| $ck$ | $ABz$ | $cABz,kABz$ |

For a strict row with seam $F$ and axis $uv$, replace $Fu,Fv$ by the three tetrahedra $uv(F-w)$ for $w\in F$. For each of the three resulting abstract cell lists, the [checker](octahedral-port-flip.py) outputs a spanning path from the unique owner of $acz$ to the unique owner of $bcz$. It verifies complete coverage of the thirteen cells and every consecutive triangular contact. These finite paths depend only on the boundary labels, so whichever row is strict supplies the desired traversal.

Nazeeh Abdul-Hadi selected the unrestricted Hamiltonian tetrahedralization problem and required that counterexamples exclude every vertex mesh. OpenAI Codex enumerated the local replacements and implemented the route checks. The result is local to this disk; it applies to the [283-vertex example](traceable-one-flip.md). The [Lean port replay](../lean/OctahedralExitPaths.lean) checks the three thirteen-cell paths. The [integer controls](../descent/supporting-exits.py) show that each of the three axes can be the only strict choice. Thus every row is necessary for this particular three-candidate construction. The symmetric example also has a tie in the earlier reciprocal test.
