# Which cap can be flipped at a degree-four insertion?

Let $P$ be a convex 3-polytope in general position (no four vertices coplanar). Suppose deleting a vertex $x$ of degree four leaves a three-dimensional hull $Q$. The strictly visible boundary seen from $x$ consists of two triangles $abc,acd$. Indeed the visible disk has boundary the cycle of the four neighbors of $x$. It has no internal vertex, since a vertex interior to the visible disk ceases to be a hull vertex after insertion. A triangulation of a quadrilateral with no internal vertex has one diagonal. Label its ends $a,c$.

Fix a vertex tetrahedralization of $Q$. The tetrahedra incident with its boundary edge $ac$ have the ordered form
$$ac u_0u_1,\; ac u_1u_2,\;\ldots,\;ac u_{m-1}u_m,\qquad u_0=b,\;u_m=d.$$
This follows by intersecting a small normal disk at an interior point of $ac$ with the incident cells. The cases below have $m\ge2$, so the two visible faces have distinct supporting tetrahedra.

Project along the line $ac$ onto its perpendicular plane, taking the image of $ac$ as origin $O$. Write $\rho_i$ for the ray from $O$ through the image of $u_i$ and $\sigma$ for the ray opposite the image of $x$. The tangent wedge of $Q$ at $ac$ runs from $\rho_0$ to $\rho_m$ with angle strictly smaller than $\pi$. The intermediate rays occur in increasing order. The image of $x$ is strictly across both bounding lines by visibility. Thus $\sigma$ is strictly inside the wedge. General position excludes coincidences of $\sigma$ with any $\rho_i$.

**Projection test.** The bipyramid flip on $xacb$ and $acbu_1$ exists exactly when $\rho_1$ precedes $\sigma$ in wedge order. The flip on $xacd$ and $acdu_{m-1}$ exists exactly when $\rho_{m-1}$ follows $\sigma$. In particular at least one flip exists. Both exist precisely when $\sigma$ lies strictly between $\rho_1$ and $\rho_{m-1}$.

**Proof.** The first pair is flippable exactly when $xu_1$ crosses the relative interior of $abc$. At its first entry into $Q$, that segment must hit either $abc$ or $acd$: a segment entering the interior of a convex body first hits its visible boundary. Here it enters the interior before reaching $u_1$, since $u_1$ belongs to no visible or coplanar facet and lies strictly on the inner side of both visible facet planes. More explicitly, immediately before $u_1$ the segment is strictly inside each facet through $u_1$ (the supporting inequalities are strict at $x$) and each other facet (strict at $u_1$). General position excludes entry through an edge: such a hit would make $x,u_1$ and the edge endpoints coplanar, unless $u_1$ were one of those endpoints, which it is not.

The projected segment from $x$ to $u_1$ therefore meets one of the wedge boundary rays at this entry point. The line through $O$ and the image of $x$ divides the wedge at $\sigma$. Except at its starting point, the segment lies strictly on the side of that line containing $\rho_1$. If that is the $b$ side, the segment cannot meet $\rho_m$, so it enters on $abc$; if it is the $d$ side, it enters on $acd$. This proves the first test, and reversing the wedge proves the second. The inequalities $\rho_1\le\rho_{m-1}$ in wedge order and $\rho_i\ne\sigma$ give the conclusion. When both tests pass, the simultaneous replacement proposition in [the construction argument](../construction.md) lifts every old Hamiltonian path. When only one passes, the proposition does not apply to the other visible face. ∎

## Repairing the nine-point example

Use the coordinates and names of the nine-point example in this directory. The fan is $acbp,acpq,acqd$, with leaves $abph$ and $adqk$ at the two ends. Only the cap at $acd$ passes the test: in the plane of projection, $-\bar x=(2,-3)$ lies between $\bar b=(3,-6)$ and $\bar p=(6,-3)$. Both cap cells may instead be left intact. Either of the two following flips of old tetrahedra then restores a spanning path.

* The segment $bq$ meets $acp$ at $b+3(q-b)/7=(19a+5c+60p)/84$, in the relative interior of both. Flip $abcp,acpq$ to $abcq,abpq,bcpq$. The new dual path in full is $abhp,abpq,bcpq,abcq,abcx,acdx,acdq,adkq$.
* The segment $pd$ meets $acq$ at $p+4(d-p)/7=(a+7c+20q)/28$. Flip $acpq,acdq$ to $acdp,adpq,cdpq$. The full path is $abhp,abcp,abcx,acdx,acdp,cdpq,adpq,adkq$.

Each identity certifies the convex bipyramid for its flip. Each consecutive pair of cell labels shares three vertices. The example therefore admits a repair by freeing one more old fan cell. Testing the two immediate cap flips addresses just those two moves. Excluding *every* tetrahedralization preserving a specified set of old cells requires the separate finite obstruction in this directory. No general guarantee of a repair by one additional flip follows from the angular test.
