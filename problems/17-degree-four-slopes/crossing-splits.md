# Restoring a split vertex in a fixed drawing

The [thirteen-vertex census](thirteen-triangle-free.md) generates graphs by deleting two independent edges from a quartic predecessor and joining their four endpoints to a new vertex. Inserting the vertex at a transverse crossing of the deleted edges, clear of all other edges, preserves their directions. A vertex elsewhere may also use the existing palette. This distinction matters even in the finite census.

| Test on the published twelve-vertex drawings | Successful predecessor edge pairs | Thirteen-vertex isomorphism classes reached |
|---|---:|---:|
| Combinatorially eligible inverse split | 1,002 | 31 |
| Some position of the new vertex works in the same five directions | 45 | 17 |
| The old crossing itself works | 29 | 13 |

The middle line is exhaustive over the real plane for the given old coordinates. In a proper four-spoke star the four neighbors cannot all be on one line through the center: two must lie on the same ray and the nearer would block the other. Thus two spokes determine nonparallel lines, and their intersection uniquely determines the center. For each neighbor pair and pair of nonparallel palette directions, intersect the two corresponding lines. Check every resulting candidate for distinctness, the four directions, and incidences against *all* edges in the new graph. A successful center lies at the old crossing exactly when each deleted edge's endpoints are collinear with it. Properness of the star then puts the center strictly between those endpoints. This test also rejects a crossing on a surviving edge.

Run `python3 palette/split_extension_audit.py` from this folder. It regenerates the 1,544 predecessors, uses the existing [coordinate certificates](palette/twelve-quartic-points.jsonl), and performs rational intersections in homogeneous integer coordinates. For each accepted star it identifies the target's isomorphism class. All 31 targets have independent five-slope certificates. The fourteen missed classes establish a limitation of these particular predecessor placements.

## A cutwidth bound for arbitrary orders

Consider any proper drawing of a nonempty 4-regular graph G with k distinct directions. A *strand* is a maximal path of edges that continues straight through every internal vertex. The incident edges on any one ray are unique by properness, so this continuation is unambiguous. Each such path is strictly monotone along its line and has two ends. Let s be their number, and let nⱼ count vertices with exactly j pairs of opposite incident rays. Counting strand ends gives

$$
s=2n_0+n_1.
$$

The cutwidth cw(G) is the minimum, over vertex orders, of the largest number of edges crossing from a prefix to its complement. For every such drawing,

$$
\operatorname{cw}(G)\le s-\lceil s/k\rceil+1 .
$$

Choose a direction containing the most strands, say h strands. Order vertices first by projection onto a normal to this direction, then by position along the direction. Every other strand is strictly monotone in the first coordinate and contributes at most one edge across any prefix. Across a prefix there is at most one partly processed level of the first coordinate. All h chosen-direction strands together contribute at most one crossing edge there: on that line each edge joins consecutive vertices in line order, and simplicity rules out two copies of the same edge. They contribute none on the other levels. Thus this order has width at most s−h+1, and h≥⌈s/k⌉. Crossings between nonincident edges do not affect the count.

An inverse split at a proper transverse crossing of exactly two edges subdivides both strands and leaves s unchanged. More generally, removing a single edge increases s by at most one, since removing it from its strand leaves at most two pieces. Adding a single edge to a proper drawing increases s by at most one. For an arbitrary legal inverse split that keeps old positions, the two deletions and four insertions can therefore increase s by at most six. Placing the new isolated vertex first after the deletions is valid because it is clear of every retained edge. Starting from a quartic base on B vertices and using t inverse splits away from the old crossing, with all other restorations at proper crossings, gives s≤2B+6t.

In an n-vertex graph with edge expansion η (every set of at most n/2 vertices has at least η times its size in outgoing edges), every vertex order has at least η⌊n/2⌋ edges crossing its middle cut. Consequently

$$
\eta\lfloor n/2\rfloor \le (1-1/k)(2B+6t)+1 .
$$

For a family with uniform positive expansion, either the base size or the number of restorations away from crossings must grow linearly in the graph order, in the sense that their sum is Ω(n). This applies even to the [quartic expanders admitting four prescribed directions](four-slope-covers.md). Thus this lower bound measures the cost of a construction method; the graphs in that example have ordinary slope number four.

[StrandSweep.lean](lean/StrandSweep.lean) formalizes the monotone-path counting step: a strictly increasing path of integer ranks crosses a threshold at most once, and summing over such paths bounds the total by the number of paths. The geometric strand decomposition, same-level count, expansion consequence and finite position search have the written and computational checks above.

Nazeeh Abdul-Hadi selected the unrestricted question and drawing conventions. OpenAI Codex derived the sweep bound and carried out the finite extension audit. The ordinary degree-four problem remains open in the literature checked on 3 December 2026. [Pilatte, introduction](https://jocg.org/index.php/jocg/article/download/3104/2840/8452)
