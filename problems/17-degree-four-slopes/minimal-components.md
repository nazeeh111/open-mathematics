# The two disconnected twelve-vertex graphs requiring six slopes

Up to isomorphism, exactly two disconnected graphs of maximum degree at most four on twelve vertices require six slopes. Both consist of K₅ and a copy of K₃,₄ with additional edges on its four-vertex side. In one graph the additional edges form a matching of size two. In the other there is only one additional edge. Thus deleting one edge from the original witness produces the unique **edge-minimal disconnected obstruction at the minimum order**. The subsequent [connected twelve-vertex check](twelve-vertices.md) excludes any further examples at this order.

## The seven-vertex palette test

Denote the two seven-vertex graphs by H and H′ respectively. For a graph of order at most seven and maximum degree at most four, the five directions of a regular pentagon suffice exactly when it contains no H′ as a subgraph.

For order at most six this follows from the [six-vertex pentagon check](nine-vertices.md). Disconnected graphs at order seven can therefore share the palette by translation. Complete a connected seven-vertex graph to an edge-maximal one under the degree bound. The [small-order catalogue](nine-vertices.md) gives two quartic and seven deficient representatives. One of the quartic representatives is H. Of the eight others, six admit proper placements by intersecting lines in the pentagon directions. The [exact replay](palette/seven_pentagon.py) specifies their vertex orders and checks feasibility in Q(√5). Three searches add an auxiliary edge to determine the coordinates; deleting it gives the required drawing. Of the two remaining graphs, one has a leaf. Draw its six-vertex remainder and use a short free ray at the neighbor. The other is K₅ with an edge replaced by a three-edge path; insert two subdivision points on that edge away from crossings.

The [punctured enumeration](five-palette-pin.md) excludes H′, and hence H, from the pentagon palette. Every cross edge of H is equivalent under permutations preserving its two internal matching edges. The replay gives exact coordinates for H with one cross edge removed, checking every edge for blockers. Thus every subgraph missing a cross edge is drawable. If all cross edges remain and neither matching edge is present, K₃,₄ fits into an alternating regular decagon: place the two parts on even and odd slots. All cross-chords use the same five evenly spaced directions, up to rotation. The other possibilities are precisely H′ and H.

## Why these are all the disconnected obstructions at order twelve

In a disconnected twelve-vertex graph, each component has at most eleven vertices. Unless K₅ occurs, the [common rational five-palette](eleven-vertices.md) draws them all. If K₅ occurs, its equality case forces the pentagon palette up to an invertible linear transformation. Exactly seven vertices remain, so the test above applies. Both obstructions have upper bound six by the existing six-direction drawing of the larger graph.

For edge-minimality, deleting a cross edge or the sole internal matching edge of H′ leaves a pentagon drawing. Deleting an edge in K₅ also allows five: the punctured clique and H′ both admit the rational five-palette. The larger graph contains the smaller one. [Rational drawings of both punctured graphs](five-palette-pin.md)

## A forbidden subgraph criterion beyond twelve vertices

Start with any collection of graphs of order at most seven, then add paths of length at least four with old endpoints and fresh internal vertices, respecting maximum degree four. The resulting graph needs more than five slopes **if and only if it contains K₅ and H′**. When it does, its slope number equals six.

Indeed, neither subgraph can use a new degree-two vertex, and K₅ is a saturated component. If the starting graph contains no K₅, draw it in the rational five-palette. If it contains K₅ but no H′, use the pentagon palette. The [fixed-placement extension theorem](long-paths.md) restores every path with those five directions. Conversely K₅ and H′ together exclude five. The same extension theorem supplies the common six-direction upper bound for this entire class.

Nazeeh Abdul-Hadi selected the problem and drawing conventions. Codex derived this classification using the earlier finite catalogues, checked the remaining pentagon drawings and wrote the replay. Run `python3 palette/seven_pentagon.py` from the problem folder. The normalized H′ exclusion also has a [Lean kernel certificate](lean/PuncturedPentagon.lean). The full classification uses the written reductions and exact Python checks.
