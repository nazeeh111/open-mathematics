# The port of a one-bridge graph

**Partial result, 2 December 2026.** The universal star six-edge-coloring assertion is equivalent to its restriction to the following families of connected cubic loopless multigraphs:

1. All bridgeless cubic multigraphs.
2. Graphs with one bridge, a three-vertex component on one side as in the [cubic completion reduction](cubic-completion.md), and a bridgeless component B on the other side in which the bridge endpoint x lies on no cycle of length at most four.

The restriction in item 2 concerns cycles through x. Short cycles elsewhere are allowed. In this remaining family, a prescribed six-coloring of B can require two successive recoloring moves before the bridge can be attached. Here a move may reassign *any number* of edges from two chosen color classes using either of those two colors, provided the new coloring is proper and star.

The [problem listing](https://lefttosolve.com/p/opg-star-chromatic-index-of-cubic-graphs) still displays the general assertion as open. The local structure for a blocked leaf is closely related to Lemma 3.1 of [Lei, Shi and Song](https://arxiv.org/pdf/1701.04105). We use their Lemma 3.2(a) below and make no priority claim for critical-graph restrictions.

## Reduction of the one-bridge family

By the earlier completion theorem it suffices to consider the two families above without a cycle restriction. In B every vertex has degree three except x, which has degree two. It suffices to color B with a new pendant edge at x. Indeed, the small component is a triangle with its edge opposite the bridge doubled. Its four edges and a pendant copy of the bridge admit five distinct colors. The [bridge gluing lemma](bridges.md) joins the colorings. A rooted two-cycle at x is impossible: its two edges to the same neighbor would leave that neighbor with a third edge that is a bridge of B.

Assume the bound for bridgeless cubic multigraphs. For **every** edge e of B, subdividing e gives a bridgeless graph with two distinct degree-two vertices, x and the new subdivision vertex. Join each of these to a different fresh vertex and join the two fresh vertices by a doubled edge. This cubic completion is bridgeless: each new attachment lies on a cycle through the other attachment. A coloring restricts to the subdivided B **with a pendant at x**, using its attachment edge as the pendant. Deleting the two halves of e also supplies a coloring of B−e with this pendant. Thus if B itself fails the bound, every edge deletion and vertex deletion succeeds. If B is colorable but B with the pendant fails, every edge deletion of the latter succeeds, including deletion of the pendant. In either case one obtains a vertex-critical graph in the sense of Lei, Shi and Song.

Suppose x lies on a triangle. If B were uncolorable it would be star 6-critical by the preceding deletion argument. Its degree-two vertex x has adjacent neighbors, excluded for k=6 by Lemma 3.2(a) of [Lei, Shi and Song](https://arxiv.org/pdf/1701.04105). Thus B is colorable.

Now suppose x lies on a square x–u–h–v–x and on no triangle. Suppress x to make the edge uv. This gives a loopless bridgeless cubic graph: every old cycle through x shortens to a cycle and the new edge is on one. The triangle u–h–v is induced with single edges. There was no old uv edge by the triangle assumption. If uh were doubled, then u and h would have all their incidences inside the square and v would have only one edge leaving it. That edge could neither stay in the square nor be a bridge of B. The same argument applies to hv. The bridgeless-cubic hypothesis colors the suppressed graph. The [triangle-edge subdivision theorem](square-subdivision.md) then colors B.

In either case a pendant can be added to **any** such coloring of B at x. To see why, let the two edges at x have colors a,b and ends u,v. Only a three-edge path colored a,t,a or b,t,b starting at x can forbid an otherwise proper pendant color t. To block all four remaining colors requires four distinct second-edge colors at u and v, with the indicated continuations. On a triangle the edge uv occupies two of the four slots with the same color. On a square the two edges uh and vh would have to continue at h in colors a and b respectively. Since all four second-edge colors are outside {a,b}, only one incidence at h remains available for both continuations. Both cases contradict complete blocking. This part also follows from the leaf-neighborhood argument in [Lemma 3.1](https://arxiv.org/pdf/1701.04105). It completes the equivalence with the narrower one-bridge family.

## Deciding all recolorings within a pair of classes

Fix colors a,b and make all edges currently carrying one of them free. All remaining edges keep their colors, outside {a,b}. For a proposed pendant color r, add the pendant as another free edge if r belongs to the pair, and as a fixed edge otherwise. The following test is exact.

- Reject an equal-colored incident fixed pair, an already alternating fixed four-edge window, or a window of four free edges. On the last window properness would force alternation.
- Form an auxiliary graph with one vertex for each free edge. Join incident free edges. Also join opposite free edges of a simple four-edge path or four-cycle whenever the other opposite positions have the same fixed color.
- The assignment exists exactly when the auxiliary graph is bipartite. If the pendant is free, choose the orientation of its bipartition component that gives it r.

For the proof, opposite entries from disjoint palettes cannot agree. Every remaining possible alternating window either has all entries in a single palette, covered by the static checks and properness, or requires equality across one of the specified auxiliary edges. Consequently a proper Boolean labeling of this graph is both necessary and sufficient. In a coloring of the original graph, every alternative labeling is obtained by independently exchanging the two colors on connected components of this auxiliary graph. Its edges include constraints from length-four windows as well as ordinary incidence. Subcubicity bounds the number of windows per edge by a constant, so for a fixed pair this decision can be made in linear time from incidence lists, including for multigraphs.

## A bridgeless block that requires two moves

The [fixture](pendant-pair-fixture.json) lists the endpoints and original color of each edge. It is a connected simple graph on 87 vertices with 130 edges, no bridges and degree three everywhere except at vertex 0, which has degree two. The shortest cycle through vertex 0 has length eight. The original coloring uses six colors and is star.

For each of the 15 color pairs and each of the six possible pendant colors, the exact test rejects the augmented graph. This excludes even simultaneous flips on arbitrarily many auxiliary components for a single pair. Two moves suffice:

1. Change edge 11–13 from color 1 to 3.
2. Change edge 3–7 from color 0 to 1. The pendant can now take color 2.

Both intermediate colorings are star. Thus the minimum number of two-color moves from this prescribed coloring to an extendible one is exactly two. Another simultaneous repair changes edges 0–1 and 0–2 from 0,1 to 4,0 and gives the pendant color 1. This changes two old edges using three classes. Attaching the fixed three-vertex component gives a 90-vertex cubic graph with exactly one bridge and a verified global six-coloring.

[Run the replay](pendant_pairs.py) with `python3 pendant_pairs.py`. It checks the old coloring, deletes each edge to test for bridges, rejects all 90 assignments by the bipartite criterion, and validates both repairs and the cubic completion. The fixture was constructed by joining color constraints along paths and filling the other degree deficits. Independent Codex review used a separate traversal of simple paths and cycles and confirmed all 90 failures, the block degrees and the port cycle length.

[BinaryRepair.lean](BinaryRepair.lean) proves the generic recoloring equivalence in Lean 4.19.0. Its structural hypothesis says consecutive edges of a window are incident. The theorem reports propext and Quot.sound, with no native decision procedure or unproved problem-specific axiom. The finite graph check and the narrowed cubic reduction above are outside that formal proof.

Nazeeh Abdul-Hadi specified the conjecture, multigraph scope, verification requirements and publication conditions. OpenAI Codex derived the reduction and recoloring test, constructed the example, and performed the independent checks. The universal six-color conjecture remains open.
