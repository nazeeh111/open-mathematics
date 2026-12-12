# An apex reduction with unrestricted degrees on its rim

Fix a vertex $u$ of a convex 3-polytope. Let $I$ consist of the other vertices sharing **no true facet** with $u$. Suppose every vertex in $I$ has true degree at most four. Either of the following suffices for a vertex-only tetrahedralization with a Hamiltonian face-dual path.

1. The graph induced by $I$ is connected or empty.
2. Every true facet missing $u$ is triangular.

There is no bound on the degrees at $u$ or on its rim, or on the cycle rank of the inner graph. In the second case the facets containing $u$ may have arbitrary sizes.

## Dissection and one component

Use the disk $D$ of facets avoiding $u$. Whenever two disk rim vertices lie on the same facet, split along their segment if it is a diagonal in the current polygon. Repeat until no such diagonal remains. Cut the disk along every interior edge with both ends on its original rim, including any new ones. Each cut $ab$ gives a full triangular section $uab$ by the supporting-line argument of [the forest theorem](inner-forest.md). These diagonals and cuts never modify the degree of an interior vertex.

Every resulting disk is a single all-rim triangle or has no rim chord, and in the latter case each of its faces has an inner vertex and each rim vertex has an inner neighbor. Indeed a rim vertex without one would have just its two rim edges and both would be on a common face. A polygon with three rim vertices has an available diagonal or is an all-rim triangle, isolated by the cuts. In each nonsingleton disk the inner graph is connected. Within each face the inner vertices form a nonempty connected chain or cycle, and neighboring faces share an edge with an inner endpoint. Thus the nonsingleton disks correspond exactly to the components of $I$.

The [one-mark proof](../gluing/marked-disk.md) applies to each nonsingleton disk. It needs a connected interior graph, an attachment at every rim vertex, no rim chord, and the impossibility of a branch trapped inside a $K_4$. The last follows from three-connectivity of the original skeleton since the interior graph is unchanged. Hence a cone from $u$ on that disk gives a path, with one rim contact available on request. If there is at most one such piece, root there or at any tetrahedron for an empty $I$. All remaining attachments are single tetrahedra. Restore them with the [strict flip or flat switch](tree.md#constructions-attaining-the-bounds). This proves case 1.

## Several components

Under hypothesis 2 every cut $ab$ is a true edge. In a nonsingleton disk we can prescribe **both** rim sides in the preceding cone construction, allowing a local change of mesh. If an inner vertex has true degree three there is no hard pair. Otherwise use any inner degree-four vertex, which has four triangular faces. The [quadrilateral replacement rule](../gluing/four-rim.md#a-replacement-rule) works unchanged, since the four-spoke construction applies inside an arbitrary apex cone.

Root at a piece with a path and attach parent before child. Each intermediate union is convex by the full sections. Single tetrahedra are handled as before. For a nonsingleton child let the section be $uab$, with host owner $puab$. Write $L$ for the chain of lateral triangles over the child rim from $a$ to $b$ avoiding the side $ab$, each with apex $u$. It has at least two members. The rest of the child's exterior is its base disk $D'$.

Every nonsection facet of the child supports the joined hull. If its plane contains $p$, it intersects the section along a side, by the same convex planar hull argument as in [the marked construction](../gluing/marked-disk.md#gluing). It cannot do so along $ab$, a true exposed edge. Planes through $ua$ or $ub$ contain $u$, so are lateral and contain no base triangle. In particular all base triangles give positive cones from $p$. Any flat lateral triangles form a prefix and/or suffix of $L$. Indeed a supporting plane through $ua$ cuts out a facet at $u$ and its incident sector in the vertex figure is a single interval starting at $ua$ (likewise at $ub$). A flat prefix makes the contact across $pua$ unavailable and a flat suffix similarly excludes $pub$.

The convex hull of the child and $p$ adds just $puab$, since only the section is strictly visible. Cone from $p$ over the base and the remaining positive lateral triangles. This fills that hull, omitting whole coplanar facets through $p$, just as in ordinary pulling. Every required exterior interface remains intact. Along a flat lateral sector the new boundary fan from $p$ replaces the old fan, which is allowed since all affected triangles lie in the exterior supporting plane and none is a pending section through the interior of the original hull.

* If the path uses both $pua$ and $pub$, the entire chain survives. Break it between any two successive triangles. Insert the two-contact traversal of $D'$ between them using the corresponding two rim sides.
* If the path uses $pab$ and one of $pua,pub$, start at that lateral end, traverse the positive chain and then the base with contacts on the last chain side and $ab$.
* If at most one contact is used, start at that lateral end when prescribed, otherwise at any surviving lateral end. Traverse the chain and finish through the base ending on $ab$. If the chain is empty, use the base alone with $ab$ as one contact.

In these instructions the two-contact rule on $D'$ is used with apex $p$ in the enlarged convex region. Its interior four-spoke stars remain complete and the replacements retain every port triangle. Substitution for the host owner therefore preserves the path, completing case 2.

The argument leaves open multiple components separated by diagonals in nonsimplicial base faces. Then a base triangle can lie in a supporting plane through $p$ along $ab$. It also gives no general reduction for a component containing high-degree inner vertices.
