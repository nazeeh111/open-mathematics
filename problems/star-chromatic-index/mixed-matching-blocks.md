# Five colors for cubic replacements with three types of block

**Partial theorem, 3 December 2026.** Let S be any nonempty finite cubic loopless multigraph. At every vertex independently choose one of the following blocks: K₂,₃ with the three degree-two vertices as ports, the Petersen graph minus a vertex, or the Heawood graph minus a vertex. Attach the three old incidences bijectively to the three ports, in any order. The resulting cubic graph has star chromatic index **exactly five**. If at least one block is K₂,₃, requiring all edges between blocks to have the same color raises the exact minimum to **six**.

The [earlier three-port theorem](three-port-reductions.md) established the five-color bound for mixtures of Petersen and Heawood blocks with all joins monochromatic. Adding K₂,₃ forces a different construction. The argument below uses two colors for the joins of a skeleton with a perfect matching, then handles bridges separately. The [problem record](https://lefttosolve.com/p/opg-star-chromatic-index-of-cubic-graphs) and [2026 Halin paper](https://doi.org/10.3934/math.2026124) concern the unrestricted, still open, six-color conjecture.

## What a join must preserve

Give every port a temporary pendant edge, called its cap. For each color t different from its cap color, measure the length of the alternating continuation after the cap, beginning in color t. This is 0, 1 or 2 in a star coloring of these simple blocks. If two caps of the same color are replaced by one joining edge, it suffices that the two lengths sum to at most two for each t.

Indeed, an alternating window containing a join internally and otherwise staying in the two incident blocks has length bounded by one plus that sum. Distinct ports are nonadjacent. Thus if a four-edge window uses two joins, they must be its two terminal edges, and the same window with pendant endpoints has already been checked inside one block. The same argument covers windows using only a terminal join. The condition works simultaneously at all joins and allows the skeleton to have parallel edges.

## Templates when the skeleton has a perfect matching

Write M for a perfect matching and F for the complementary cycle factor. Direct each cycle of F, including two-cycles with parallel edges. Give M-joins color 0 and F-joins color 1. Call a port outgoing or incoming according to its F-edge. Initially consider a vertex with a parameter X in {2,3,4} different from the parameter at its successor on F. Write Y for that successor's parameter and Z for the remaining color. The outgoing port will have flank colors {0,Y}, and the incoming port has {Y,Z}. The two flank sets at an F-join are disjoint because the outgoing Y equals the incoming vertex's X.

Call K₂,₃ and the punctured Heawood graph type K for this proof, and the punctured Petersen graph type P. At a K matching port use flanks {1,X}, with the arm of color 1 of length one. At a P matching port there are two available choices:

* For a P–P matching edge, use {Y,Z} with both arms of length one. Any overlaps are short on both ends.
* For a K–P matching edge, use {1,Y} with the color-1 arm of length one. This works whenever the parameter at K differs from the successor parameter Y at P.

For a K–K matching edge, different endpoint parameters suffice. Here and below a short arm has length one after the cap. All claims about the templates are certified by the following words for X=4,Y=2,Z=3. Permute these three names for any other order.

| Block and matching neighbor | Coloring word |
| --- | --- |
| K₂,₃ | 014120132 |
| Heawood | 014120132243101043432 |
| Petersen adjacent to K | 012102132034134 |
| Petersen adjacent to P | 023120123134014 |

The first nine positions list (cap, first arm, second arm) at the matching, outgoing and incoming ports, in that order. For K₂,₃ the arms go to its first and second hub. For the other blocks the arm and remaining edge orders are those in the [three-port calculation](three-port-reductions.md). Every permutation of the three ports is realized by a block automorphism; the arm ordering used to record the words imposes no restriction on the original incidence assignment.

## Removing a loop in the parameter constraints

The mixed matching condition would require a parameter to differ from itself when a matched type P is immediately followed by its K mate on F. These matched pairs are disjoint. Combine each such pair into one temporary vertex of the directed F-cycle with no matching constraint. It has a parameter X and a different successor parameter Y, just like an ordinary vertex, and supplies the same external incoming and outgoing flank sets.

For X=2,Y=3 use the Petersen word **013134123024024** and the K₂,₃ word **012143130**, now listing the ports in order (matching, incoming, outgoing). The matching caps have just a common short color 1. The other internal join has just a common short color 3. The incoming port of P offers {3,4}, and the outgoing port of K offers {0,3}. For a Heawood mate one can substitute its ordinary template with a permutation of secondary colors and of the two cyclic ports: the replay checks that every resulting arm length is at most its K₂,₃ counterpart. Thus the combined vertex has the required behavior.

A directed cycle of length at least three stays of length at least two, since the combined pairs are disjoint. Shortening a two-cycle to a loop means that the matching and both cycle edges join the same two vertices. This is an isolated triple bond. In its mixed case use K₂,₃ hub rows 132 and 403 and the Petersen word 012120130234134, with matching cap 0 and the other two caps 1 on both sides. These three joins satisfy the length test, with a dominated Heawood replacement again available. All other triple bonds remain ordinary two-cycles.

## Choosing three parameters

Build a simple constraint graph J on the remaining cycle vertices, retaining only one edge in case of repetition.

1. Join consecutive vertices of each shortened F-cycle.
2. Join the ends of each K–K matching edge.
3. For each remaining K–P matching edge join its K endpoint to the F-successor of its P endpoint.

The preceding combination step removes exactly the potential mixed loops. A proper three-vertex-coloring of J supplies the parameters. To prove it exists, repeatedly delete vertices of degree at most two, to be colored in reverse order later.

On any F-cycle containing both K and non-K vertices (P or temporary), remove each run of non-K vertices forwards. Its first vertex has degree at most two: it owns no matching constraint and its predecessor is K, so it receives no shifted constraint under rule 3. Every subsequent vertex has lost its predecessor and receives at most one shifted constraint. Now remove the K runs backwards. The last K has lost its successor. Each K owns at most one extra constraint. Only the first K of the run might also receive a shifted constraint, and it already lost its predecessor. This reasoning includes runs of length one and repeated neighbors on a two-cycle.

The pure cycles that remain have maximum degree at most three. A pure K vertex receives no shifted edge from its predecessor. A pure non-K vertex owns no matching constraint and receives at most one shifted edge. Brooks's theorem colors each component with three colors unless it is K₄ (odd cycles also take three). In such a K₄ every vertex must retain both distinct F-neighbors and its one extra neighbor. Hence it contains whole pure F-cycles and these must form a single four-cycle: a two-cycle has only one distinct F-neighbor. A non-K four-cycle cannot supply the extra edges internally, since each extra constraint has a K endpoint. A pure K four-cycle can do so only if all four vertices are matched within it by the two diagonals. This was already an isolated K₄ component of the original skeleton.

For this isolated exception number the vertices 0,1,2,3 and give the rows at each vertex the following neighbor orders and K₂,₃ hub colors:

| Vertex | Neighbor order (matching first) | Hub rows |
| --- | --- | --- |
| 0 | 1,2,3 | 402 and 123 |
| 1 | 0,2,3 | 340 and 124 |
| 2 | 3,0,1 | 204 and 143 |
| 3 | 2,0,1 | 320 and 142 |

The pendant colors are 0,1,1 in each displayed order. The six pairs of cap profiles are compatible. Each row can be replaced by an oriented, relabeled ordinary Heawood template with no longer arms. This finishes the five-color bound for every skeleton with a perfect matching.

## Bridges and sharpness

For a general connected cubic skeleton remove all bridges. Each nontrivial remaining component B is bridgeless with degrees two and three. If B has at least two deficient vertices, join them individually to distinct vertices of a new cycle (a double edge for two vertices). This gives a bridgeless cubic completion. If it has just one deficient vertex, join it by a bridge to the remaining degree-two vertex of a triangle with its opposite edge doubled. This is cubic with one bridge. A connected cubic multigraph with at most one bridge has a perfect matching. These completions and the matching theorem are detailed in the [cubic reduction](cubic-completion.md). If B is already cubic it needs no completion.

Expand the completed skeleton, color it by the perfect-matching construction, then restrict to the expanded B and a pendant copy of each outgoing connector. The extra endpoints can be taken distinct as the added attachments have distinct ports. A singleton bridge component is a single block with three caps, already colored by its template. Reassemble along the tree of bridge components. At each bridge permute the entire new side's palette to match the cap color and to make the two pairs of flank colors disjoint. Four colors remain after fixing the cap, which suffices. This preserves every previously joined block and leaves the other caps available. The same one-join argument gives a five-coloring of the whole graph.

Every component containing K₂,₃ needs at least five colors. In a proposed four-coloring, each of the two hubs misses one color. On each of the three two-edge paths between them, with colors a,b, one end must miss the other end's color. Otherwise the two outside half-edges colored b and a extend this path to a forbidden alternating path or square. Each hub's missing color can protect at most one of the three paths. Components without K₂,₃ have the lower bound from the [cube-cover argument](three-port-reductions.md).

If every connector must have the same color, a K₂,₃ block cannot use that color on any of its six internal edges, because each touches a port. The block needs five internal colors, proving the restricted lower bound of six. Six suffice by taking independent star five-colorings on the interiors and using a fresh sixth color on the joins. Two joins cannot be separated by a single internal edge. In particular, just one K₂,₃ block can change the optimum under the monochromatic matching restriction even while the unrestricted optimum remains five.

## Related sufficient condition for six

The connector argument applies more broadly to an induced matching M (its endpoints induce precisely the edges of M). If deleting M leaves a star five-colorable graph, give M the sixth color. Any four-edge alternation involving this color would have two edges of M separated by one other edge, contradicting inducedness.

In a cubic loopless multigraph on n vertices with k edges in M, let B be the remaining vertices. Counting between the endpoints of M and B yields 3n−10k=2|E(B)|. In particular the average degree after deleting M is at least 12/5. Equality means that B is independent. In that case deleting M gives a bipartite graph of degree bounds two and three on its two parts. Theorem 2.8 of Casselgren, Granholm and Raspaud gives a star five-coloring for simple inputs. Parallel pairs can be handled by induction. Their degree-two endpoint has no other edges; their other endpoint has at most one other edge to a vertex w in the degree-two part. Delete both endpoints, color the remainder, and restore the edge at w first. Now w has at most one other neighbor, so excluding its incident color and the at most two other colors at that neighbor suffices. Finally give the parallel pair two different colors outside the restored edge's color and the other color at w, if present. A four-edge window using one parallel copy must go through that flank, whose color differs from the copy. An isolated pair is immediate. Thus equality in the counting bound always suffices for six colors. [Bipartite star coloring theorem](https://arxiv.org/abs/1912.02467)

## Checks and scope

Run `python3 matching_blocks.py` and `lean MatchingPoleProfiles.lean` in this directory. The Python replay verifies the words on edge IDs, computes their alternating arms and checks the exceptional joins, including substitutions of Heawood templates. Lean 4.33.1 kernel-checks the K₂,₃ and Heawood ordinary words and profiles, and the four K₄ rows and their mutual joins. The Petersen mixed-pair templates, the parameter graph, bridge reduction and the lower bounds are outside that formal statement. Independent Codex review checked the mixed-pair constraint, deletion order, parallel cases and five-color gluing.

Nazeeh Abdul-Hadi specified the original conjecture and the requirements for evidence, verification and publication. OpenAI Codex developed and checked this partial result. No priority claim is made. The general star six-edge-coloring problem remains open.
