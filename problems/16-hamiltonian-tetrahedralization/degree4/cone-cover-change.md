# How one vertex insertion changes cone path covers

Let $Q$ be a convex 3-polytope and $P=\operatorname{conv}(Q\cup\{x\})$. Assume all the old vertices remain extreme, $x$ has degree $d\ge4$ in $P$, and no four vertices are coplanar. For a vertex $q$ of $Q$, let $c_q$ denote the minimum number of disjoint paths covering the face-adjacency dual of the cone at $q$. Single cells count as paths. Then
$$
c_q(P)\ \le\ c_q(Q)+\lfloor d/2\rfloor-1 .
$$
In particular, an arbitrary degree-five insertion raises the fixed-apex optimum by at most one. The constant one is attained. At degree five the reverse comparison also holds for every surviving apex: $|c_q(P)-c_q(Q)|\le1$.

Minimizing the insertion inequality over $q$ shows that the minimum over *all* pulling apices increases by at most the same amount, since $P$ additionally allows the new apex $x$. The sharpness example below concerns a fixed apex. The deletion inequality compares only apices present in both hulls.

## Counting old and new pieces

The visible triangles of $Q$ triangulate a $d$-gon with vertices the neighbors of $x$. Its replacement on the boundary of $P$ is the fan from $x$ over the polygon perimeter. This follows by projecting the visible patch from $x$ onto a plane through the vertex figure: the visible surface fills the figure and any old vertex strictly inside that patch would cease to be extreme. The tetrahedra in either cone at $q$ correspond exactly to the boundary triangles missing $q$, and dual edges correspond to shared sides of those base triangles. Thus the exterior nodes and their mutual edges stay fixed. A port is the possible contact across a perimeter edge. It may be absent if the exterior triangle contains $q$.

Fix an old path cover. Let $r$ be the number of path components left on the old patch after cutting its edges to the exterior, and let $s$ be the number of used ports. Each such local component has at most two external contacts, so $r\ge\lceil s/2\rceil$. Preserve every edge of the chosen cover between exterior nodes. Replace the old patch by a single path visiting the new patch, joined at $B$ of its ends to the exterior without creating a cycle. The number of paths changes by exactly $s-r+1-B$: removing $s$ old contacts increases the count by $s$, discarding the old local pieces subtracts $r$, and the new path with its joins contributes $1-B$.

* **Apex off the rim.** The new patch is a $d$-cycle with one port per node. If $s=0$, the old patch is nonempty, so the change is at most zero. Otherwise open the cycle at a used port and join it to the exterior, giving $B=1$. This suffices if $s\le d-2$. For $s\in\{d-1,d\}$, three cyclically consecutive ports are used. At least one of the two neighboring pairs in this triple belongs to different exterior path pieces: on each exterior path piece at most two used ports occur, including the case of a single vertex. Open the cycle between the selected pair, and join both ends, giving $B=2$. The change is then at most $\lfloor s/2\rfloor-1$.
* **Apex on the rim.** Exactly $d-2$ new nodes survive, forming a path with one port per node. There are at most $d-2$ used ports. If $s\le d-4$, keep the new path separate. The change is at most $\lfloor s/2\rfloor+1\le\lfloor d/2\rfloor-1$. Otherwise at most one of the $d-2$ ports is missing among the used ones, so one end of the path has a used port. Join there, giving $B=1$ and a change at most $\lfloor(d-2)/2\rfloor$.

These replacements preserve even disconnected exterior path segments with a free endpoint. They may discard old contacts across the perimeter.

## The pentagonal reverse bound and sharpness

The following state calculation supplies the deletion direction. Label the old visible triangles $012,023,034$ and the new triangles $xi(i+1)$ with indices modulo five. Delete all triangles containing the apex. For comparison in either direction consider all subsets of the source's usable ports, and all partial matchings of those ports. One matching edge represents an exterior path component joining two contacts. An unmatched port has a free exterior end. Exterior components without contacts are unchanged and need no state. A one-vertex exterior component with two contacts is represented by the same pair as an exterior path of positive length. Contracting these components affects neither the cycle test nor the comparison of edge counts.

For each state require all selected contacts in the source, and permit any subset of them in the target. Enumerate internal edge subsets and reject choices which, with the exterior matching, contain a cycle or exceed degree two. For each side maximize the number $E$ of chosen internal and port edges. An infeasible source state need not be compared. With $n$ local triangles, the difference of the quantities $n-E$ gives the change in path count, because the exterior vertices and their original cover edges are identical between the two sides. Considering only previously used target ports gives an upper bound valid even if others become newly available.

| Surviving $q$ | Insertion states | Largest increase | Deletion states | Largest increase |
|---|---:|---:|---:|---:|
| Outside the pentagon | 112 | 1 | 142 | 1 |
| Fan center 0 | 1 | 1 | 14 | 1 |
| Ear 1 or 4, each | 12 | 1 | 14 | 0 |
| Diagonal endpoint 2 or 3, each | 4 | 1 | 14 | 1 |

In particular, deletion does not worsen the cone optimum at an ear of the resulting visible pentagon triangulation. The [state checker](cone-cover-change.py) exhausts the edge subsets and matchings with the displayed counts. In the [frozen-cone fixture](pentagon_search/frozen.py), the old $q$-cone has a Hamiltonian path. The new $q$-cone retains all five designated exterior tetrahedra and therefore has no Hamiltonian path. The insertion bound gives its exact path-cover number of two. This example leaves the unrestricted tetrahedralization question open.

Nazeeh Abdul-Hadi selected the universal vertex-only problem and required a counterexample to exclude all tetrahedralizations. OpenAI Codex derived the fixed-apex bound and checked the pentagonal state calculation. These conclusions are outside the Lean verification.
