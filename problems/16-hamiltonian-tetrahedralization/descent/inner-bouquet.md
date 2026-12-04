# Exact path-cover loss at a prescribed apex with polygonal facets

For any list of integers $s_1,\ldots,s_k\ge3$, $k\ge1$, there is a convex polyhedral type with $k$ polygonal faces of the specified sizes meeting at a vertex $c$. At a designated vertex $u$, the minimum number of disjoint dual paths covering a vertex tetrahedralization coned from $u$, minimized also over all choices of facet diagonals, is **exactly $k$**. At a specified rim vertex one cone has a Hamiltonian path. Both conclusions hold for every convex realization. In particular two triangular inner facets meeting at just one corner already suffice for failure at the designated apex, even though its noncofacial graph is connected.

## Boundary map and convex realization

Draw $k$ polygonal disks in the plane meeting only at $c$, in cyclic order. Each has $s_j-1$ private corners. Read their exterior facial walk as $x_0,\ldots,x_{m-1}$, $m=\sum_j s_j$, recording $c$ once at the start of each polygon. Indices on the whole walk are cyclic. Surround them by a rim with one vertex $r_i$ opposite each oriented exterior side $x_ix_{i+1}$. Fill the intervening region with the triangles

$$
L_i=x_i x_{i+1} r_i,\qquad V_i=x_{i+1}r_i r_{i+1}.
$$

This is the collar of the exterior walk: each side has one triangle $L_i$ and each consecutive pair of sides has one corner sector $V_i$, including each occurrence of $c$. Close the rim on its other side with the triangles $T_i=u r_i r_{i+1}$. This gives a simple plane graph. It stays connected after removal of any two vertices. With $u$ removed, at most one additional vertex is missing, the surviving rim is connected and every surviving polygon corner has at least two distinct rim neighbors before removal. With $u$ present it joins all surviving rim vertices. A corner cut off from the surviving rim must have lost both of its rim neighbors. In that case no polygon corner was removed; the connected polygon graph still has a neighbor on the rim since $m\ge3$. Steinitz's theorem gives a convex realization, and uniqueness of the spherical embedding identifies its facets with the listed faces. In this map the noncofacial graph at $u$ is the union of the $k$ polygon boundaries sharing $c$, of cycle rank $k$.

## Lower bound for every cone at the designated vertex

The tetrahedra at $u$ are in bijection with triangles in the base disk. Remove the $m$ cells on the triangles $L_i$. The remaining dual has $m+k$ components. Each $V_i$ is isolated, and each of the $k$ triangulated polygon interiors supplies one connected component. Different polygons meet at most in $c$. This count is independent of their triangulations. Removing $m$ vertices from a disjoint cover by $p$ paths leaves at most $p+m$ nonempty path fragments. They must cover every remaining component, which forces $p\ge k$.

For equality fan every polygon from $c$. Within one block use local indices $0,\ldots,s-1$, starting at $x_0=c$. Write $F_i=c x_i x_{i+1}$ for $1\le i\le s-2$. A path visits $F_{s-2},\ldots,F_1$ and then $L_0,V_0,L_1,V_1,\ldots,L_{s-1},V_{s-1}$. The last $V$ uses the corner $c$ of the next occurrence. These $k$ paths partition the base disk.

## Exact answer with the facet diagonals fixed

Fix *any* triangulation of each polygon, and let $p_j$ be the minimum number of paths covering the triangle-adjacency tree inside polygon $j$. The exact minimum for this particular $u$-cone is $\sum_j p_j$. Deleting the $m$ lower cells from any path cover leaves fragments covering the $m$ isolated cells and each polygon separately. This requires at least $m+\sum_j p_j$ fragments, giving the lower bound.

For attainment choose minimum covers of the polygon trees. Each tree has an ear triangle of degree at most one. It is an endpoint or singleton in the chosen cover, and it owns a polygon side. For each polygon choose one such side and mark its outside neighbor $L_i$. Orient the corresponding local path to finish at its ear and extend it across that side to $L_i$. From there follow the cyclic alternating list $L_i,V_i,L_{i+1},V_{i+1},\ldots$ until immediately before the next marked lower triangle. These $k$ intervals partition the mixed triangles even when there is just one mark. Retain all other local paths. This constructs the asserted cover without prescribing its endpoints.

For example, a hexagon triangulated by its alternating central triangle and three ears has a four-vertex star as its triangle tree. It contributes two paths, whereas a fan on the same hexagon contributes one. The example can be repeated independently on every hexagonal face.

## A Hamiltonian cone at a rim vertex

Keep the same fans. In each ordinary block traverse the triangles in this order:

1. $T_0,\ldots,T_{s-2}$.
2. The pairs $(V_i,L_i)$ in decreasing order from $i=s-2$ to $0$.
3. $F_1,\ldots,F_{s-2},L_{s-1},V_{s-1},T_{s-1}$.

This path covers the block once. Its last top triangle shares a side with the first top triangle of the next block. In fact the block paths together give a Hamiltonian cycle of the entire triangulated boundary.

Use the last rim vertex $r_{m-1}$ as cone apex. Its five incident triangles belong to the last block. In that block they have local labels $T_{s-2},T_{s-1},V_{s-2},V_{s-1},L_{s-1}$. Use the ordinary traversal for all earlier blocks. For the last block take $T_0,\ldots,T_{s-3}$, then the pairs $(V_i,L_i)$ with $i=s-3,\ldots,0$, and finish with $F_1,\ldots,F_{s-2},L_{s-2}$. This visits precisely the remaining triangles with successive side contacts, including when $s=3$ or there is only one block. All facets containing the selected apex are true triangles. Coning the visited triangles to it therefore gives nondegenerate tetrahedra filling the polytope in every realization.

## Reproduction and scope

Run `python3 descent/inner-bouquet.py` from the problem folder, or append a list of polygon sizes. The [checker](inner-bouquet.py) builds the face incidences, checks the separator and verifies the concatenated paths and boundary cycle by vertex intersections. For triangular polygons, the $u$-cone dual is bipartite with classes of sizes $3k$ and $4k$. The [Lean 4 proof](../lean/BouquetCover.lean) verifies the path-cover lower bound from color-class imbalance in any bipartite graph. Run `lean BouquetCover.lean` with Lean 4.19.0. The family construction, separator argument for general polygons, and cone geometry are written proofs.

Nazeeh Abdul-Hadi specified the unrestricted vertex-only question and required any negative answer to exclude every mesh of the same polytope. OpenAI Codex developed the construction and proofs and performed the computational checks.
