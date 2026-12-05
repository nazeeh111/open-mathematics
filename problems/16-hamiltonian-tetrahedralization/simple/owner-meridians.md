# Packing owner transitions around a line

Let $T$ be a face-to-face tetrahedralization of a convex 3-polytope $P$. Fix two distinct extreme vertices $p,q$ of $P$. Call a true hull edge $e=uv$ a **contact for this pair** if its endpoints differ from $p,q$ and both $puv$ and $quv$ are triangles of $T$. In particular this occurs when two adjacent triangular hull facets containing no marked vertex have incident mesh tetrahedra with respective marked tips $p,q$.

**Angular packing.** View each contact edge $e$ in the oriented pencil of halfplanes bounded by the line $pq$. Its relative interior occupies an open circular arc $I_{pq}(e)$ of length strictly between $0$ and $\pi$. The arcs for distinct contact edges have disjoint interiors. In radians,
\[
\sum_{e\text{ a contact for }p,q} |I_{pq}(e)|\le 2\pi.
\]
The conclusion uses no regularity, no simpliciality of unrelated hull facets, and no general-position assumption.

## The meridian section

The line through $p,q$ intersects $P$ precisely in $[p,q]$, by extremality. It misses the entire edge $e$: a functional exposing that true edge is strictly smaller at $p,q$, hence also on their segment. Orthogonal projection of $e$ to a plane normal to $pq$, with the line projecting to the origin, therefore gives a segment avoiding the origin. Its directional arc has length less than $\pi$. Zero angular width would put $p,q,u,v$ in one plane. In that plane the functional exposing $uv$ puts $p$ and $q$ strictly on the same side of the line $uv$. The triangles $puv,quv$ would then overlap on both relative interiors near an interior point of $uv$, contradicting the mesh. Thus the arc is positive. Two different contacts can have a common limiting direction at an endpoint.

Suppose two open arcs overlap. Choose a halfplane $M$ in their open intersection, avoiding directions to all hull vertices off $pq$. It intersects the relative interiors of the two edges at distinct points $s,t$. The section $P\cap M$ is a convex polygon with $pq$ as one side. Both $s,t$ are extreme points of that polygon: the supporting functional exposing the corresponding edge attains its maximum there at precisely the one intersection point. Also $p,q$ are extreme in every convex section containing them. On the other boundary arc of the polygon, suppose their order from $p$ to $q$ is $s,t$. The diagonals $pt$ and $qs$ of the convex quadrilateral $p,s,t,q$ cross in both relative interiors. They belong to the triangles joining $p$ to the edge at $t$ and $q$ to the edge at $s$, respectively. Every interior point of each diagonal lies strictly inside its respective triangle, since $s,t$ are interior to the original edges. This contradicts the face-to-face condition. Swapping $s,t$ proves the same conclusion for the other order. The packing bound follows on the circle of directions about the *oriented* axis $pq$.

For a quantitative estimate let $D$ be the diameter of $P$, and let $n$ be a unit normal of the plane $pqu$. If $w$ is the angular width of $uv$ about $pq$, then
\[
w\ \ge\ \sin w
 =\frac{|n\mathbin{\cdot}(v-u)|}{\operatorname{dist}(v,\operatorname{line}(p,q))}
 \ \ge\ \frac{|n\mathbin{\cdot}(v-u)|}{D}.
\]
This is the two-dimensional sine formula applied after orthogonal projection normal to $pq$.

## Using disjoint protected disks

Suppose $k$ marked original vertices collectively meet every tetrahedron. In a face-connected disk of true triangular facets containing no marked vertex, each boundary triangle has one marked owner: the fourth vertex of its unique incident tetrahedron. If two owners occur, following a dual path inside the disk finds adjacent faces with different owners. Their edge is a contact for that owner pair.

Consequently, fix $\delta>0$ and use disks with pairwise disjoint interior edges. For each marked pair $p,q$, let $B_{pq}$ be any upper bound on the number of these disks having a potential transition edge of angular width less than $\delta$ for this pair; edges touching $p,q$ are omitted from this count. The number of owner-free disks that can contain a transition is at most
\[
\sum_{\{p,q\}} \left(B_{pq}+\left\lfloor 2\pi/\delta\right\rfloor\right).
\]
For a disk counted outside the exceptional set, select a single edge with the actual transition. Distinct disks supply distinct edges. Sum the circle bound separately for each owner pair. A true edge of zero angular width can be omitted from the exceptional count as well, since it can never be a contact.

This estimate requires geometric control of the narrow edges to force a monochromatic disk. Conversely, it is generally impossible to declare a particular protected disk monochromatic in every mesh even for two fixed external owners. For a true facet $F$, write $d_F$ for its affine support positive inside, and put $t_F=d_F(q)/d_F(p)$. Whenever these positive ratios have distinct minimum and maximum on the disk, choose a generic ratio $r$ strictly between them. Lowering $p$ to $-1$ and $q$ to $-r$ gives a strict cell $pF$ on one side of the threshold and $qF$ on the other. All full-dimensional lower cells contain at least one lowered vertex; a compatible pulling refinement with the two marked vertices first keeps every cell owned even if the hull has polygonal facets elsewhere. This uses the [two-height support calculation](sparse-weights.md). The ratios cannot all be equal when the disk contains the full star of a private hull vertex and a facet missing that vertex. The supporting planes at that vertex have just its homogeneous point in common because their normals span three-space. The remaining plane excludes it, whereas a common ratio $r$ would put the nonzero homogeneous vector $(q,1)-r(p,1)$ in the kernel of every plane.

## Exact checks

The [checker](owner-meridians.py) enumerates all 74 cube meshes and all 25 meshes on seven moment-curve vertices. It inspects every owner pair and every true edge for the two required mesh triangles. In total it verifies 900 and 1,447 simultaneous-edge comparisons, respectively. The cube supplies a concrete incompatible control. With binary lexicographic labels and poles 0,1, edges 26 and 37 project to the same positive arc. The interiors of triangles 037 and 126 meet at $(1/4,1/2,1/2)$, as the checker verifies with positive integer barycentric weights. Run `python3 simple/owner-meridians.py` from the problem folder.

Nazeeh Abdul-Hadi specified the unrestricted vertex-only objective and the all-mesh criterion for a counterexample. OpenAI Codex derived the angular restriction and implemented the exact combinatorial and geometric controls. The [Lean module](../lean/geometry/OwnerMeridians.lean) proves the strict planar chord intersection, barycentric lift and disjoint-interval count. The convex section giving those hypotheses is a written argument.
