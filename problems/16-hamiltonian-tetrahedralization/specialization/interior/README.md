# An interior quadrilateral where independent diagonal repairs lose the path

Consider this integer-endpoint family for $0\le t\le1$.

| Vertex | Coordinate | Vertex | Coordinate |
| --- | --- | --- | --- |
| $a$ | $(0,0,0)$ | $b$ | $(40,0,0)$ |
| $c$ | $(50,30,0)$ | $d$ | $(0,40,-t)$ |
| $u$ | $(10,10,40)$ | $v$ | $(20,20,-30)$ |
| $h$ | $(16,2,12)$ | $k$ | $(22,30,-11)$ |

At zero the equatorial quadrilateral $abcd$ separates a quadrilateral pyramid with apex $u$ from a second pyramid with apex $v$. There is also a tetrahedron $abuh$ stacked on the upper triangular face $abu$ and a tetrahedron $cdvk$ stacked on the lower face $cdv$. Call these the exterior cells. More precisely the whole polytope is the hull of the eight listed points, and the central bipyramid is the hull of $a,b,c,d,u,v$. The 12 boundary facets of the whole hull are
$$abh,\ abv,\ adu,\ adv,\ auh,\ bcu,\ bcv,\ buh,\ cdk,\ cdu,\ cvk,\ dvk.$$
Each strictly supports the point configuration at both endpoints of the parameter interval. All eight points are extreme; a three-polytope on eight vertices has at most 12 facets. The same facet list holds for every intermediate parameter because each oriented determinant is affine in $t$.

**Strict side.** For $0<t\le1$ the following order is a Hamiltonian path of a tetrahedralization:
$$abuh,\ abcu,\ acdu,\ abcd,\ abdv,\ bcdv,\ cdvk.$$
The checker verifies the tetrahedralization at $t=1$. All 70 oriented quadruple signs there persist on the whole half-open interval. Indeed, in the vertex order $a,b,c,d,u,v,h,k$, the determinant of $abcd$ is $-1200t$, and the values at zero and at one of each of the other 69 determinants have strictly positive product. In general position these signs determine the tetrahedron compatibility tests through the signs of the affine circuits; they also determine the boundary facets. Thus this same triangulation and path work throughout the strict side. [Exact checker](verify.py) · [Circuit compatibility and enumeration](../../obstruction/README.md)

**Limit.** At $t=0$ exactly $abcd$ has lost volume. The upper two tetrahedra induce diagonal $ac$ on the equator and the lower two induce $bd$. For instance, the triangles $abc$ and $abd$ overlap in positive area near edge $ab$, and their intersection is a proper subset of both triangles. The surviving cells therefore fail the face-to-face requirement.

Suppose the two exterior cells are fixed and the two pyramids are retetrahedralized independently. Any tetrahedron in a quadrilateral pyramid without extra vertices must use its apex and a triangle of base vertices. Each side therefore induces exactly one of the two possible base diagonals. Conformity forces agreement. For either choice the four central cells have a dual four-cycle. On each side, the two cells are adjacent; across the base, equal triangles give the two remaining adjacencies. The exterior cells are leaves attached over $ab$ and $cd$. These opposite polygon edges belong to different base triangles for either diagonal. Hence their attachments are opposite vertices of the four-cycle. A spanning path would have the leaves as endpoints, and would require a four-cycle path visiting all its vertices with opposite ends; this is impossible. This excludes **every** independent retetrahedralization of the two pyramids with the surrounding cells fixed. Both sides of the degeneracy have a common apex.

If a tetrahedron is allowed to cross the equator, the same limiting hull admits the explicit Hamiltonian order
$$abuh,\ abcu,\ abcv,\ acuv,\ aduv,\ cduv,\ cdvk.$$
Alternatively the equator can be kept by changing one exterior cell: the order $abcv, acvk, advk, acdk, acdu, abcu, abuh$ uses a conforming interface on $ac$. The exhaustive verifier counts 119 labeled triangulations at zero. Five keep both exterior cells. Two of those respect the equator, and both fail; among the three that cross the equator, two have a spanning path. Thus the example measures the cost of the local constraint and provides positive witnesses for the original polytope.

## Both adjacent chambers

The same determinant tests hold for $-1\le t<0$, with only the sign of $abcd$ reversed. At each of $t=+1$ and $t=-1$ the verifier enumerates 128 triangulations. In each chamber the 119 meshes omitting $abcd$ are exactly the 119 triangulations at zero as labeled sets of tetrahedra. All nine other meshes in each chamber have a Hamiltonian dual path. For each of these it checks the four neighbors along the faces of $abcd$. At positive $t$ the upper pair meets the plane along diagonal $ac$ at zero and the lower pair along $bd$; at negative $t$ these diagonals exchange roles. In both chambers removal of the flat tetrahedron therefore leaves incompatible triangulations of the quadrilateral in all nine cases. This classifies all 128 triangulations in each chamber, independently of which paths one chooses in them.

## Which paths survive a one-sided diagonal switch?

There is an exact test when the two upper cells have common apex $u$, all four faces of the disappearing cell were interior, and the lower cells already use $bd$. Suppose the rest of the complex, including the lower cells, remains compatible outside this local degeneracy. The upper pyramid and flat cell can be replaced by $uabd$ and $ubcd$ over diagonal $bd$. The two new cells are adjacent across $ubd$. Associate each old exterior contact to its owner after replacement:

| New upper cell | Old contact faces on the sides or on the bottom |
| --- | --- |
| $uabd$ | $uab,uda,abd$ |
| $ubcd$ | $ubc,ucd,bcd$ |

Restrict the old Hamiltonian path to the three old cells $uabc,uacd,abcd$. Record each maximal consecutive run through these three cells, with the zero, one, or two exterior contacts that immediately precede or follow it.

* For a single run, the switch preserves its traversal if it has at most one contact or if its two contacts have different owners. In these cases traverse both new cells in the appropriate order.
* For two runs, it suffices and is necessary for this substitution to assign one new cell to each: all contacts of a run must be owned by its assigned cell, with the two assignments distinct. Substitute the corresponding singleton for each run.
* Three runs cannot be replaced within this region while maintaining their individual traversals.

These exhaust the possibilities for disjoint paths covering a two-vertex graph. They preserve the contacts and all portions of the old path outside the patch. They also apply with the roles of the two sides reversed whenever the side to be switched has the common apex. They impose no restriction on a construction that changes the outside path or uses crossing tetrahedra.

Run `python3 verify.py` in this directory, with assertions enabled. Only the Python standard library and the [project enumerator](../../obstruction/enumerate.py) are required.
