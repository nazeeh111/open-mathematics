# Exact cost of independent interior stellar subdivisions for a dual path

Fix a vertex-only tetrahedralization $T$ with simple cell dual $G$ on $n$ nodes. In any chosen subset of the original tetrahedra, insert one interior point per cell and cone each of its four faces to that point. The new points all have degree four, and no two share a mesh edge. Write $s(G)$ for the fewest insertions giving a Hamiltonian dual **path**, with free endpoints. A single original cell has cost zero. For $n\ge2$,

$$
 s(G)=\min_H (|E(H)|-n+1)
     =\min_H (n_3(H)+n_4(H)),
$$

where $H$ ranges over connected spanning subgraphs of $G$ with exactly two odd-degree vertices. Here $n_j(H)$ counts its degree-$j$ vertices. An empty feasible set gives infinite cost. In particular the zero-cost case is exactly traceability of the original dual.

## Projection, including coincident projected endpoints

A selected dual node expands to a four-clique. Distinct old contacts attach to distinct clique nodes. The used edges between old groups on a Hamiltonian path form a connected spanning subgraph $H$. In their path order they are an Euler trail, because an original shared triangular face supplies just one edge between groups. A repeated visit to an original cell is possible only if the cell was refined.

For distinct projected endpoints, every degree-two transit or degree-one endpoint is visited once. Each degree-four transit and each degree-three endpoint is visited twice. All these repeated nodes require refinement. Conversely choose any Euler trail in such an $H$. Refine exactly those repeated nodes. At a degree-four node the two visits each use the two clique members at the specified ports. At a degree-three endpoint, use its two prescribed ports at the transit visit; at the terminal visit connect its one used port with the fourth, unused clique member. The order at the terminal visit puts its used port next to the exterior cell. Thus every cell is visited once. Counting the trail's $|E(H)|+1$ node occurrences proves the two displayed objectives agree. It also covers prescribed distinct endpoint groups by restricting the two odd nodes to those groups.

If both ends are in the same group $z$, the projected trail instead closes at $z$. For a given connected even $H$ on at least two nodes, this is achievable with exactly $n_4(H)+\mathbf{1}_{\deg_H(z)=2}$ refinements. The group $z$ must be refined since it contains two distinct final endpoints. At degree four its first and last port owners form singleton terminal visits, and its middle visit uses the other two owners. At degree two its two terminal visits can divide the two remaining clique members between them. All other degree-four groups are handled as before. For one old tetrahedron the unrefined singleton path suffices under the usual convention; a stellar subdivision gives distinct endpoints if specifically required.

A closed projection can never improve the free-end minimum. If $H$ is a cycle, deleting any edge gives an unrefined path. Otherwise pick a degree-four node $v$. An Euler circuit splits there into two nonempty excursions, each starting and ending at $v$. Delete the first edge from each. The two remaining trails end at $v$ and together cover all nodes, so the resulting subgraph stays connected. Its odd nodes are the two distinct other ends of the deleted edges. The degree of $v$ drops to two, and no other vertex becomes a new degree-three or degree-four node. The open cost is at most $n_4(H)-1$. In particular, a finite [cycle cost](stellar-trail.md) of $r>0$ gives a path cost at most $r-1$. If an unrefined cycle exists, both costs are zero.

## Bounds and a linear program

Every bridge of $G$ must occur in a spanning Euler trail. Crossing a bridge once separates its two ends, hence the bridge tree must be a path when $s(G)$ is finite. If $p(G)$ is the minimum old path-cover number, then $s(G)\ge p(G)-1$. Deleting one occurrence of each twice-visited vertex in an open Euler trail leaves at most $s(G)+1$ path segments and covers every old node once. More locally, letting $R$ be the repeated vertices of a feasible open trail and $c$ the number of connected components, every $S\subseteq V(G)$ satisfies

$$
 |R\cap S|\ \ge\ c(G-S)-|S|-1.
$$

Indeed removing the occurrences in $S$ from the ordered trail leaves at most $1+|S|+|R\cap S|$ segments.

For an exact integer program take $x_e$ for an edge of $H$, $y_v$ for an endpoint and $r_v$ for a repeated node, all binary. Minimize $\sum_v r_v$ with

$$
 \sum_v y_v=2,\qquad
 \sum_{e\ni v}x_e=2+2r_v-y_v,\qquad
 \sum_{e\in\delta(S)}x_e\ge1\quad(\varnothing\ne S\subsetneq V(G)).
$$

The degree equations enforce precisely the four allowable local cases and the cuts enforce connectedness. Replacing binary membership by the interval $[0,1]$ gives a lower bound. The component inequalities above may be added with $|R\cap S|$ replaced by $\sum_{v\in S}r_v$.

## Convex examples with sharp costs

Use an axial fan on a convex bipyramid over a planar $k$-gon, $k\ge3$. The poles and consecutive rim vertices give a cycle of $k$ tetrahedra. At a chosen rim edge add a new hull vertex beyond its two incident boundary facets, and keep the two tetrahedra coned to those facets. Such points form an open set near the edge midpoint: moving outward from an interior point through this midpoint violates precisely the two incident supporting inequalities. Other original rim sides retain both their incident triangles, so the same operation can be performed at any subset of them. Each chosen side adds a triangle to the dual attached only at its axial cell. This uses the [two-facet insertion](trail-sink.md).

* **Every rim side.** The cost is $k-2$. At each of the $k$ pendant triangles whose three nodes contain no global endpoint, both private nodes have degree two in $H$. All three triangle edges are forced, and connectedness and even parity at its attachment force both backbone edges there. At least $k-2$ different attachment nodes must be refined. For attainment delete one backbone edge and, at each of its ends, one edge to a private pendant node. The backbone is now a path, the two private nodes are its Euler trail's odd ends, and just the other $k-2$ attachments have degree four.
* **Alternate rim sides.** Use a $2r$-gon, $r\ge2$, with attachments on alternate sides. The cycle cost is $r$: the degree-two nodes in any spanning even subgraph force both their incident edges, and every edge has a degree-two end. The path cost is exactly $r-1$. An open Euler subgraph can omit at most two edges, since each omission forces a distinct degree-two node to become an endpoint. The full graph has $|E(G)|-|V(G)|=r$, yielding cost at least $r-1$; the excursion argument attains it. This lower bound holds even in the linear relaxation. Summing $2-\sum_{e\ni v}x_e=y_v-2r_v$ over the original degree-two nodes bounds $\sum_e(1-x_e)$ by two. Thus the one-unit saving from a positive cycle cost is the strongest uniform saving, for every $r\ge2$.

For a general-position hull the [collapsible construction](collapsible.md) supplies at least one mesh with a finite cycle cost. The bound above saves a point whenever that cost is positive. Combined with the linear cycle bound it gives at most $\max(0,n_P-6,2n_P-17)$ independent degree-four interior points for a spanning path when the hull has $n_P\ge5$ vertices. The fixed-mesh cost can grow arbitrarily even on the bipyramid-based examples. The original conjecture asks whether *some* vertex-only mesh of each hull has cost zero.

Run [stellar-path.py](stellar-path.py) with standard-library Python. It independently enumerates the spanning subgraphs and the actual expanded-graph Hamiltonian paths on all 31 connected simple graph types on at most five nodes, with equal results including infeasibility. It verifies the geometric cell labels, spanning paths and predicted costs on both convex families, and directly checks small family instances by both searches. Closed projections with degree-two and degree-four starting groups are tested separately.

Nazeeh Abdul-Hadi specified the unrestricted vertex-only objective. OpenAI Codex derived the fixed-mesh formula and implemented its checks. Choosing a zero-cost triangulation for every convex 3-polytope remains open.
