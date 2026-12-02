# A vertex-only flip forced in every realization of the McKay patch

**Theorem.** For every convex realization of the specified 84-vertex simplicial boundary type, exactly sixteen original apices have a pulling triangulation one strict $2\to3$ flip away from a Hamiltonian mesh. No pulling mesh is already Hamiltonian. Thus the minimum flip distance from the set of pullings to a Hamiltonian mesh is one throughout the realization space, including realizations with coplanar quadruples. The edge flipped can depend on the realization. [Boundary data and proof excluding all pulling apices](../hard-instance/) · [Original coordinate-specific distance certificate](one-flip.md)

The geometric step is local. Fix any two of the three ports of the 37-triangle patch used in the construction. When the apex lies outside its vertex set, a single forward flip strictly inside the patch always permits a spanning traversal from one prescribed port to the other. Here a port is the patch triangle owning a seam edge. The assertion applies when this patch occurs as a disk of true facets on any simplicial convex polytope. Its boundary has three edges and its interior vertex links are those of the given disk. The underlying non-Hamiltonian fragment was used by Escalona, Fabila-Monroy and Urrutia. [Original construction, §4.1](https://arxiv.org/abs/1210.5484)

## From a missing triangle to three tetrahedra

Write $v$ for the pulling apex. Suppose the graph of base facets has a path visiting every triangle of a patch except one, $qxy$, with the specified ports as endpoints. Let $pxy$ be its neighbor across $xy$ and an internal node of that path. The path must use the two other sides of $pxy$, since $qxy$ is omitted. If $pq$ crosses the relative interior of $vxy$, the two old tetrahedra $vpxy,vqxy$ can be flipped. With $x,y$ ordered so the path enters the host through $px$, replace the single occurrence of $vpxy$ by
\[
              vxpq,\quad xypq,\quad vypq.
\]
The three cells fill the same convex bipyramid and consecutive cells share full triangles. Both external contacts are preserved. This inserts the missing cell's region using only original vertices. The reversed list works in the opposite direction.

To test strict flippability without assuming general position, project the base disk centrally from $v$ to a vertex-figure plane. It triangulates a convex polygon there: every ray through the ray cone at $v$ ends on the base disk and its last point is unique. The projected triangles are nondegenerate. The two neighboring projected triangles at $xy$ form a strictly convex quadrilateral exactly when the projected segment $pq$ crosses the relative interior of the projected edge $xy$. In that case the actual segment $pq$ meets the ray through a relative interior point $z$ of $xy$. Its point on that ray lies strictly between $v$ and $z$. Indeed $z$ is the last hull point on the ray, and the interior of $pq$ cannot meet the exposed hull edge $xy$. This proves the required strict geometric flip. Conversely an interior crossing of $vxy$ projects to an interior crossing of the edge.

If the flip fails, the edge is **blocked** at an endpoint: the two projected angles there in the incident triangles sum to at least $\pi$. Both endpoints cannot block a single edge, since the two opposite angles are positive. At an interior projected vertex of degree at least five, two incident edges that are nonconsecutive about the vertex cannot both be blocked there. Their two pairs of angles are disjoint, and at least one further angle is positive, whereas the total is $2\pi$. This argument includes equality at a single blocked edge. The local flip criterion is the usual convex-quadrilateral test for a plane straight-line triangulation. [Souvaine, Tóth and Winslow, *Simultaneously flippable edges in triangulations*](https://csabatoth.org/SimFlippable%2B.pdf)

## A short contradiction for each pair of ports

Use the [canonical hull labels](../hard-instance/polytope.json), with patch facets numbered 45 through 81 and port facets 45, 46 and 47. For each row below, every indicated leaf can be omitted while the remaining 36 patch triangles form a spanning path between the given ports. The certificate program finds those paths by a small exact depth-first search and then checks every triangle and step of each path. All hosts used below are internal to these paths.

| Ports | Omissible triangles used in the proof |
| --- | --- |
| 45, 46 or 46, 47 | 60, 62, 63, 64, 67, 68, 74, 77, 78 |
| 45, 47 | 62, 67, 68, 69, 74, 75, 77, 78, 80 |

Write $(a,b)$ to mean that $a$ blocks the edge with endpoints $a,b$. Suppose every candidate edge in the following two chains fails to flip. For the first row the chains are
```text
(33,35) → (36,33) → (32,36) → (27,32) → (33,27) → (35,33)
(35,33) → (36,35) → (41,36) → (42,41) → (35,42) → (33,35).
```
For the second row, use
```text
(41,36) → (42,41) → (35,42) → (37,35) → (43,37) → (41,43) → (36,41)
(36,41) → (35,36) → (33,35) → (36,33) → (41,36).
```
Every implication $(a,b)\Rightarrow(c,a)$ is checked from the given facet lists. Both $ab$ and $ac$ are interior edges of the patch, each incident to an omissible triangle and its host. Vertex $a$ is strictly interior to the patch, has degree at least five, and no incident triangle has corners $a,b,c$. Hence $ab$ and $ac$ cannot both be blocked at $a$; if $ac$ fails to flip, $c$ must block it. Each pair of chains implies both orientations of its initial edge. At least one candidate edge is therefore strictly flippable in every realization. Choosing its omissible triangle and applying the three-cell replacement proves the port assertion. This proof only uses angles at private vertices of the patch, whose links persist in any ambient simplicial realization.

## Completing the 84-vertex paths

For each apex 10, 14, 18, 19, replace the 37 patch facets temporarily by one node attached at ports 45 and 46. The four certified exterior paths visit this node once, internally, and exhaust the remaining disk. Substituting a spanning path of the patch minus an omissible triangle and performing one legal flip gives a Hamiltonian mesh. Rotation of the four labeled branches of the hull carries the proof to
\[
 \{10,14,18,19\}+\{0,20,40,60\}.
\]
Only the facet-incidence symmetry is used, so the conclusion requires no metric symmetry. The sixteen are exhaustive by the [fixed-apex cost census](../simple/steiner-cost.md): a single forward flip achieving a Hamiltonian path forces the original pulling disk to have repeat cost at most one. To see that lower bound directly, contract the three new cells to one node in the path's projected walk. All surviving exterior links are traversed at most once. Re-expand the two old cells at the contracted node, using their one shared link either once or twice. Choose the multiplicity to satisfy the desired endpoint parity on one old cell. Parity at the other follows from parity at the contracted node. The connected lifted multigraph spans both cells and has at most two odd nodes. Traversing an Euler trail repeats at most one edge. An inverse $3\to2$ flip from the pulling mesh cannot reach a Hamiltonian result either: in the same construction expand the contracted node into the original three-cell clique using a connected selection with any prescribed even set of odd vertices (all three edges for none, a two-edge path for two), without duplicating an edge. This would give a spanning trail in the original subcubic pulling dual and therefore a Hamiltonian path, which the fragment obstruction excludes. The negative part of the per-apex census uses solver UNSAT results.

Run `python3 midpoint_flip.py` here. It verifies the combinatorial proof without external packages or an angle solver. On the stored integer coordinates it also checks the midpoint-walk flip at 154–160–154 for apex 10, and independently checks a strictly legal flip and an entire 161-cell mesh for each of the sixteen apices. Each path verification includes all 12,880 pairwise geometric intersections, the triangulated boundary, volume and 160 shared-face steps. The optional `--output paths.json` exports all selected walks and ordered cells. [Exact verifier and certificates](midpoint_flip.py)

For a fixed choice of one flipped pair at each of the sixteen apices, the [rational linear certificates](apex-motion.jsonl) also certify ranges where that particular pair stays valid. Run `python3 apex_motion.py --replay apex-motion.jsonl`. At apex 10, fixing the nine indicated stationary labels suffices while the remaining 75 can move simultaneously within the given labeled boundary type. The angle proof above allows a changing flip with no stationary-label assumption.

Nazeeh Abdul-Hadi selected the unrestricted vertex-only question and the requirement for an exclusion covering every mesh. OpenAI Codex developed the blocker argument and path certificates. This proof establishes Hamiltonicity for the indicated realizations and leaves the unrestricted existence question open.
