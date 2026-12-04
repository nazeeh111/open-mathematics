# A sharp five-cell obstruction to a prescribed traversal

For a simplicial convex 3-polytope in general position, a five-cell star in an apex cone admits a local vertex tetrahedralization between **any two distinct lateral faces**. There is a seven-vertex simplicial convex polytope with one coplanar quadruple where this conclusion fails. The two specified lateral faces are internal mesh faces. Every tetrahedralization of the five-cell region fails the specified traversal. Nevertheless **all 21 tetrahedralizations of the whole polytope have a Hamiltonian path**.

Here a local traversal must cover the region, retain its triangular interfaces, start at the owner of the first specified face, and end at the owner of the second. The existence statement in general position follows from the [link-triangulation theorem](link-triangulation.md). For adjacent faces open the original five-cycle. Otherwise triangulate the link pentagon in the view from the cone apex. The three triangles form a path and the prescribed owners are distinct. For adjacent owners, the two copies of the path joined by three corresponding edges admit the traversal directly. For owners at opposite ends, flip the central pair of tetrahedra in the column whose base triangle the pole segment crosses. Its three replacement cells permit the traversal to enter and leave at the required layers. General position makes this a strict crossing.

## Exact local failure

Use the following integer coordinates, with cone apex u and disk vertex a.

| Vertex | x | y | z |
|---|---:|---:|---:|
| 0 | −798 | 0 | 399 |
| 1 | 1026 | 342 | 171 |
| 2 | 798 | 0 | 399 |
| 3 | 798 | −532 | 266 |
| 4 | 756 | −756 | 126 |
| u | 0 | 0 | 0 |
| a | 0 | 0 | 1197 |

The five lower facets are a01, a12, a23, a34, a40. The other facets are u01, u04, u14, 123, 134, as direct supporting-plane determinants verify. The only coplanar quadruple is 02ua, with crossed diagonals 02 and ua. The cone tetrahedralization from u contains two exterior cells u123 and u134 in addition to the five cells on ua. Prescribe the two local contacts **u12 and u34**, one at each exterior cell.

Viewed from u on the plane z=1 the five link corners are (−2,0), (6,2), (2,0), (3,−2), (6,−6), with a projecting to the origin. The star projects to their simple pentagon in the indicated cyclic order. Its only interior diagonals are 02 and 03. Segments 13 and 14 cross the horizontal axis to the right of x=2, outside the pentagon. Segment 24 at y=−2 has x=10/3, outside the pentagon's section ending at x=3. Consequently none of 13, 14, 24 can occur as a local edge, and there can be no four-rim tetrahedron. The only three-rim faces possible are 012, 023, 034.

There are three cases, which give three actual meshes.

1. **The axis ua is absent.** Each cell uses one pole and one of 012, 023, 034. The boundary faces on 01, 23, 34 force all three cells at each pole. The dual is a two-by-three ladder. The prescribed cells are at opposite ends of the same row, in the same bipartition class. A path through its six cells must have opposite-colored ends.
2. **The axis is present and 034 is absent.** Edge 02 cannot occur because it intersects ua strictly. Every cell must use ua, and the five lateral faces force the original five sectors. Their cycle has no spanning path between the nonconsecutive selected cells.
3. **The axis and 034 are present.** Both pole cells on 034 are forced: its triangle is internal, and these are its only possible two owners. The remaining four cells are the sectors on 01, 12, 23, 03. The four sectors form a cycle. Both connections from this cycle to the two cells on 034 use the sector on 03. To end at the owner of u34, the traversal would have to cover the four-cycle starting at the sector on 12 and ending at the opposite sector on 03, which is impossible.

## Perturbation and verification

Replace the y coordinate of a by t. The complete replay gives the following counts. A fixed exterior retains both u123 and u134.

| t | Whole-hull tetrahedralizations | With a Hamiltonian path | Fixed exterior | Fixed exterior with required local path |
|---:|---:|---:|---:|---:|
| −1 | 26 | 26 | 5 | 1 |
| 0 | 21 | 21 | 3 | 0 |
| 1 | 25 | 25 | 4 | 1 |

All three realizations have the same true facets. Every four-point determinant is affine in t. Only the determinant on 02ua changes sign between −1 and 1; the checker verifies strict signs for every other quadruple. Thus the rows for −1 and 1 hold throughout the respective punctured intervals, since signs determine all affine circuits and tetrahedron compatibilities. Two successful nearby local meshes can specialize to a region with no prescribed traversal.

Run `python3 descent/locked-pentagon.py` from the problem directory. The [checker](locked-pentagon.py) enumerates whole-hull tetrahedralizations via affine circuits and searches each relevant dual for a path. Every local mesh with these lateral faces glues to the two exterior tetrahedra, so this enumeration also exhausts all local choices. An independent verifier enumerated compatible tetrahedron collections attaining the convex hull volume and recovered the aligned row.

Run `lean LockedPentagon.lean` with Lean 4.19.0 from the Lean directory. The [Lean certificate](../lean/LockedPentagon.lean) checks the coordinate volumes and the prescribed triangular boundary modulo two. Of the subsets of the twelve admissible nondegenerate tetrahedra, exactly three pass both necessary conditions, and no permutation of any of them realizes the two requested contacts. The geometric exclusion of the three rim edges and the necessity of the volume and boundary conditions are the written part of the proof. [Finite routing tests for general five-cell templates](../lean/FiveSpoke.lean)

Nazeeh Abdul-Hadi specified the unrestricted problem and required a counterexample to exclude every tetrahedralization of the same polytope. OpenAI Codex developed the local construction, perturbation test and verification. The unrestricted conjecture remains open.
