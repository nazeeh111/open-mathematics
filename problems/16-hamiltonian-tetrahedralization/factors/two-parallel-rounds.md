# Exactly two parallel flip rounds after optimizing the pulling apex

For the [351-vertex selectively stacked simplicial type](stacked-round-barrier.md), the minimum parallel depth minimized over all choices of pulling apex to a Hamiltonian vertex mesh is **exactly two**. The lower bound allows strict $2\leftrightarrow3$ flips in either direction. The upper bound uses four cell-disjoint strict forward flips per round. Both conclusions hold for every convex realization of the specified type.

## Construction and lower bound

Replace three facets of a tetrahedron by the [37-triangle disks](../gluing/shared-seams.md) to obtain the seed with 58 vertices and 112 triangular facets. Its full boundary dual $H$ is nontraceable. Each intact disk must contain a path endpoint: a single spanning segment connecting two of its three exterior ports would close to a Hamiltonian cycle of the capped non-Hamiltonian cubic graph. Three disks require three endpoints. Call a seed facet $G$ eligible when $H-G$ is traceable. Exactly 69 are eligible. The [checker](two-parallel-rounds.py) computes the eligible set, verifies the positive path certificates and recovers a 108-cell Hamiltonian pulling cone at $q=8$. Four seed facets contain $q$, and two of those are eligible.

For each seed facet $G=abc$, stack a new tip $t$ on $abc$ and $s$ on $abt$. When $q$ belongs to the facet, set $a=q$ and take $b<c$ in the seed numbering. If this facet is eligible, also stack $z$ on $tbs$, the triangle missing $q$. For facets missing $q$, take $a<b<c$ and put the optional third stacking on $tas$. The resulting hull has $58+2\cdot112+69=351$ vertices and 698 facets.

Group the final facets by their seed facet. A group with only the two stackings contains $tas,tbs$, both missing all three original sides, with common vertices only $t,s$. If a third stacking takes place, the unstacked one of these two triangles and the three children of the other have empty common vertex intersection and still contain no original side. Thus, at any pulling apex, every group except possibly one ineligible group contains a surviving base triangle with no external neighbor. An independent replay by reverse stacking finds that all 112 groups have a protected triangle at 265 apices. At the other 86 apices exactly one group lacks a protected triangle, and that group is ineligible. The construction checker verifies the condition for every apex directly.

A successful single round from a pulling cone would give a dominating path in the cone's original dual, by the [one-round necessity theorem](cone-flip-round.md). It would visit every group with a surviving triangle having no external neighbor. Each group has at most three exterior edges, one on each original side. It allows at most one internal path visit, since two such visits need four distinct contacts. Retain that internal visit if present, otherwise keep a terminal visit. The discarded visits only trim the global path's ends, so contraction leaves a spanning path of $H$ or of $H-G$ for one ineligible $G$. Both are impossible. This excludes depths zero and one throughout the realization space.

## Four substitutions in parallel

The seed path for the pull from $q$ visits precisely the seed facets missing $q$. At every stacking in one of those groups, replace the visited node by the three children in a path with the same entrance and exit. They form a triangle in the dual, and distinct used sides have distinct owners. At a path end only one contact must be preserved. This produces a path on 674 cells of the final 686-cell $q$-cone.

For each of the four remaining groups use local labels $0,1,2,3,4,5,6=q,b,c,D,t,s,z$, with label 6 absent in an ineligible group. The exterior path's cell $0123$ is the unique host on the opposite side of $012=qbc$. Its base $123$ is a true hull facet, so its only potential path contacts are $013$ and $023$. If the host is an endpoint, use the other contact as a free end in the local substitution. Different groups have different hosts. In particular, even if two sides belong to one off-$q$ ancestor, the first stacking there separates the owners of its different sides, and later stackings preserve this separation.

The four groups account for all twelve cells missing from the path. An ineligible group contributes $0124,0145$. An eligible group contributes $0124,0146,0156,0456$. Use these two rounds:

1. In each group flip $0123$ and $0124$ across $012$. Their three replacements are $0134,1234,0234$.
2. At an ineligible group flip $0134$ with $0145$ across $014$. At an eligible group flip $0134$ with $0146$ across $014$.

The first-round pairs use four different hosts and four private group cells. The second-round pairs use one new host from each distinct first-round support and one old cell from its own group. The planes of the shared triangles $012$ and $014$ cut the entire hull in those triangles: all three sides of each were edges of an intermediate simplicial hull and remain exposed edges in the final hull. The segment between the opposite tips crosses the section, and an intersection on a side would force both tips onto the same exposed edge. Each indicated $2\to3$ flip is therefore strict. The groups can share outside boundary triangles without interfering in a round.

Replace the old host's position in the path by the appropriate row below, reversing it when the contacts are used in the other order.

| Group | Traversal from $013$ to $023$ |
| --- | --- |
| Ineligible | $0135,0345,1345,1234,0234$ |
| Eligible | $0136,0156,0456,0346,1346,1234,0234$ |

The two rows preserve the exterior contact triangles, so even adjacent hosts on the old path can be replaced. Removing four host positions and inserting two rows of each kind gives $674-4+2\cdot5+2\cdot7=694$ cells, the size of the final mesh after eight flips. Their consecutive face intersections and complete coverage are checked directly.

## Replay

The [saved certificate](two-parallel-rounds.json) contains all 698 boundary facets, apex 8, both rounds and the final ordered cell list. Run `python3 factors/two-parallel-rounds.py` from the problem directory to reconstruct it. Supplying `--json FILE` writes the certificate. The checks include the 69 eligible facets, group protection at every apex, all input and output cells of each flip, cell disjointness in each round, the triangular section edges and the final Hamiltonian path. The [explicit integer realization](two-round-coordinates.md) has coordinates of at most 46 bits in magnitude. Its [coordinate file](two-round-points.json) and the combinatorial certificate are inputs to the [Lean replay](../lean/README.md#parallel-flips-from-a-cone).

Nazeeh Abdul-Hadi specified the unrestricted vertex-only problem and required any counterexample to exclude every mesh. OpenAI Codex developed the two-round schedule and implemented the computational checks. This is an exact result on parallel depth for this type. It leaves the universal existence question open.
