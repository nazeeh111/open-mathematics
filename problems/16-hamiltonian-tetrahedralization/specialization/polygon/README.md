# Fibers over triangulations of a pentagonal pyramid

Number the base corners $0,1,2,3,4$ in cyclic order. Their projected coordinates are $(0,0),(5,0),(7,3),(4,7),(0,5)$. Give them heights $t(1,-1,5,2,4)$, and take the apex to be $(3,3,100)$, with $0\le t\le1$. The only zero four-point orientations at $t=0$ are the five quadruples of base vertices. For $0<t\le1$ all quadruples are noncoplanar with constant signs throughout the interval: their determinants are affine in $t$, and the checker compares both endpoint values.

At zero every tetrahedron contains the apex. The five possible tetrahedralizations are the cones on the five triangulations of the pentagon, one per fan center. At positive $t$ the full spatial enumeration gives six tetrahedralizations. Discarding base-only tetrahedra maps them to the five original fans with the following fiber sizes. The final column lists the number of disappearing tetrahedra in each individual filling.

| Base fan center | Six times integrated height at $t=1$ | Fiber size | Base-only tetrahedra |
| ---: | ---: | ---: | --- |
| 0 | 511 | 1 | 1 |
| 1 | 352 | 1 | 1 |
| 2 | 667 | 2 | 2, 3 |
| 3 | 312 | 1 | 0 |
| 4 | 542 | 1 | 2 |

**Independent cap count.** The lower hull of the five lifted corners is fan 3, as verified by the five-point plane-side tests. Its directed flips lead upwards along the two chains $3\to0\to2$ and $3\to1\to4\to2$. To check the directions, integrate the affine height on every triangle: six times its integral equals twice its area times the sum of its three heights. A diagonal flip changes the surface only over its projected convex quadrilateral. The two surfaces there agree along the boundary and are strictly ordered in the interior, since the lifted quadruple is noncoplanar. An upward step fills the intervening region with the tetrahedron on the four corners of the flip. The chains hence give concrete fillings by successively adding tetrahedra.

For completeness, the checker enumerates all 32 subsets of the five possible base tetrahedra independently of the full spatial triangulation enumeration. The oriented boundary of a candidate filling must equal the oriented target fan minus the lower fan; corresponding rim edges agree and contribute no vertical facets. This necessary face equation accepts precisely the fillings produced by the upward chains. In particular the two fillings over fan 2 are $0123,0234$ and $0124,0134,1234$. This proves the local count without assuming that monotone flips generate all three-dimensional triangulations.

Run `python3 verify.py` here with assertions enabled. It compares the actual cell sets from full-hull enumeration, oriented-boundary subset enumeration, and upward flips. The first check uses the [project tetrahedralization enumerator](../../obstruction/enumerate.py). [Pentagon verifier](verify.py)

## Two pentagonal facets at once

To test independence of the local choices, use the same cyclic projected data $(x_i,y_i)$ and heights $h_i$ and take ten points
$$b_i=(10x_i,10y_i,t h_i),\qquad
u_i=(8x_i-3y_i+20,3x_i+7y_i,10000-t h_i).$$
The two pentagons are supporting facets at zero. Among the 210 oriented quadruples, the ten four-subsets of the two rims are precisely the degeneracies. All other orientations stay strict with constant signs for $0\le t\le1$. This is checked at the endpoints since only the last coordinate varies, giving affine dependence of each determinant on $t$. The upper projected polygon is an invertible affine image of the original, with heights reflected, so filling toward its upper hull has the same labeled possibilities as filling toward the lower hull on the bottom polygon.

There are 4,365 tetrahedralizations at zero and 6,347 at positive $t$. For each lifted triangulation discard its base-only and top-only cells and record the two lists discarded. For every one of the 4,365 resulting triangulations, the set of observed pairs of lists equals the full Cartesian product of the two individual filling sets computed above from its two rim fans.

| Number of lifts of an original triangulation | Original triangulations |
| ---: | ---: |
| 1 | 2,855 |
| 2 | 1,274 |
| 4 | 236 |

The two coordinate families and the precise cell-set equality can be verified with `python3 two_pentagons.py`. This is a census of these realizations. [Product verifier](two_pentagons.py)
