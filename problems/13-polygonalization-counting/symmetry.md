# Symmetry as a count filter

An alternative to varying edge weights is to let a prime-order permutation act on the set of polygons. Nonfixed orbits contribute zero modulo that prime. The question is which constrained objects the fixed polygons represent.

## A reflection recovers a hull-edge count modulo two

Let $a,b$ lie on a line and let the other points $U$ all lie strictly on one side. Assume $U$ is nonempty. Reflect $U$ across the line to get $U'$, and query the ordinary polygon count on $T=U\cup U'\cup\{a,b\}$. Its parity equals the parity of the number of simple spanning polygons on $S=U\cup\{a,b\}$ containing $ab$. All coordinates remain rational under reflection in the line through two rational points.

Noninvariant polygons pair under reflection. On an invariant polygon, reflection fixes both labeled vertices $a,b$ and exchanges the two polygonal arcs between them. Indeed it reverses boundary orientation, since it preserves the bounded Jordan domain and reverses plane orientation. A reversing automorphism of an abstract cycle fixing two vertices swaps the two arcs and has no other fixed boundary point: an interior fixed point on an arc would belong to both arcs, contrary to simplicity. Each arc therefore lies in an open half-plane except at its ends. The upper arc is precisely a simple Hamiltonian path from $a$ to $b$ through $U$. Conversely, any such path and its reflection meet only at $a,b$ and form one invariant polygon. Closing the upper path with $ab$ yields the desired hull-edge bijection. The argument permits collinear triples under the usual straight-angle convention. The reduction uses a potentially degenerate query even if the original input was in general position.

This is a parity oracle for one prescribed hull edge on the original input. It does not recover its exact count or enforce an arbitrary matching. In contrast to a midpoint probe, the two reflected halves need no projection of arbitrary noninvariant solutions.

## Why a rotational copy does not give independent paths automatically

Trying to repeat a reflected construction with prime-order rotation would allow several moduli. Rotation fixes no boundary line, however. There are invariant simple polygons that visit each copy in several excursions for every number $p\ge3$ of copies.

Place three points $A_j,B_j,C_j$ in increasing radial order on each of $p$ equally spaced rays indexed modulo $p$, using the same three positive radii on every ray. Concatenate, for $j=0,\ldots,p-1$, the walks
$$
A_j, C_{j-1}, B_j, A_{j+1}.
$$
Each vertex occurs once cyclically. Within the open wedge from ray $j$ to ray $j+1$ the three edges join $B_j$ to $A_{j+1}$, $C_j$ to $A_{j+1}$, and $C_j$ to $B_{j+1}$. The only disjoint pair preserves radial order at the two ends and hence does not cross: the four endpoints in the wedge form a convex quadrilateral and these two segments are opposite sides. Different open wedges are disjoint. Each edge has its interior in its own open wedge, so the resulting polygon is simple and rotation-invariant. It uses three edges across every interface. The radii may be arbitrarily close, so separation of the copies compared with their diameters cannot exclude the example. Because nonincident edges are compact and disjoint, sufficiently small coordinated perturbations of the three vertex orbits preserve simplicity. The obstruction concerns the combinatorial interpretation of the fixed set and makes no complexity lower-bound claim.
