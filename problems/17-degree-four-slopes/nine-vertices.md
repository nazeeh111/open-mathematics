# Five slopes suffice through nine vertices

The [ten-vertex classification](ten-vertices.md) subsequently excludes order ten as well.

Every finite simple graph on at most nine vertices with maximum degree at most four has a proper straight-line drawing using at most five slopes. Every connected one except K₅ can use the same rational palette {∞,0,1,2,3}. Together with the [twelve-vertex example](README.md), this puts the minimum order of a six-slope obstruction between ten and twelve inclusive.

## Coverage and certificates

Start with a connected graph and add edges between nonadjacent vertices of degree below four until no such pair remains. The resulting graph stays connected. It is either 4-regular or its vertices of degree below four form a clique. Deleting the added edges from a proper drawing gives the required drawing.

The two enumerators list these cases separately. The quartic enumeration fixes the neighborhood of its first vertex by relabeling. The other enumeration fixes the degree profile, the clique on the deficient vertices, and the first vertex's regular neighbors. Both complete the remaining neighbor lists recursively, checking the required degrees. The isomorphism test compares adjacencies under bijections. Orbit sizes are checked against labeled counts. The quartic counts also agree with the independent [House of Graphs catalogue](https://houseofgraphs.org/meta-directory/quartic).

| Order | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Connected quartic | 0 | 0 | 0 | 0 | 1 | 1 | 2 | 6 | 16 |
| Connected edge-maximal with spare degree | 1 | 1 | 1 | 1 | 0 | 2 | 7 | 23 | 88 |

For all 149 representatives other than K₅, the integer coordinates in the certificate give distinct points. Each edge is vertical or has slope 0, 1, 2 or 3. For each third point on the supporting line the two vectors from the endpoints to that point have positive dot product, placing it strictly beyond one endpoint. Replay from the problem folder with `python3 palette/nine_vertices.py`. The replay regenerates the representatives before checking their coordinates. Z3 helped find coordinates, and the verifier uses Python integer arithmetic.

At order five, every proper subgraph of K₅ embeds into K₅ minus an edge, for which the replay checks a separate rational-palette witness. K₅ itself uses the five directions of a regular pentagon. For disconnected inputs without a K₅ component, translate rational-palette drawings into disjoint boxes. If K₅ occurs, at most four vertices remain, whose graph embeds into a separate copy of the pentagon drawing. This proves the bound including the empty graph.

## Exact values for the quartic graphs

Of the 26 quartic representatives, exactly two have slope number four. These are K₄,₄ and the graph obtained by inserting a vertex at a crossing between two disjoint edges of K₄,₄. Each other representative needs five.

Indeed, the [supporting-line argument](bipartite-palettes.md) forces at least eight hull corners in any four-slope quartic drawing. With eight vertices the only possible graph is K₄,₄ by the cyclic pairing argument there. With nine vertices all nine cannot be corners, since each direction would then pair an odd number of vertices. At the remaining vertex each direction occurs an even number of times by the degree-sum parity for that direction on the eight corners. At most two neighbors can occupy a line through the vertex. Its four incident edges therefore form two opposite pairs. Replace each pair by a single straight edge and delete their common point. The resulting drawing is proper and simple: the joined segments were already clear, and any duplicate edge would previously have contained the deleted vertex. This leaves K₄,₄. Its disjoint edge pairs form one orbit under automorphisms.

For existence, place one part at (5,0),(0,5),(−5,0),(0,−5) and the other at (3,4),(−4,3),(−3,−4),(4,−3). These are two squares on one circle, so all cross-chord directions belong to one set of four by the chord-angle formula. The segments from (5,0) to (−3,−4) and from (0,5) to (4,−3) meet at (3,−1), which is on no third edge line by substitution. Inserting that point gives the nine-vertex example.

In particular, the line graphs of the triangular prism and K₃,₃ both have slope number five. Deleting any single vertex of either line graph leaves a triangle from a cubic vertex not incident to the deleted base edge. The unique four-slope nine-vertex example loses all triangles when its crossing vertex is deleted.

Nazeeh Abdul-Hadi selected the problem and drawing conventions and set the verification criteria. OpenAI Codex developed the small-order proof, catalogue and coordinate checks. The nine-vertex enumeration has an executable certificate; a Lean proof of its completeness remains open.

## Minimum order for incompatible components

Twelve is the **exact minimum order** of a disconnected graph of maximum degree four that requires six or more slopes while every component separately admits five. The twelve-vertex example attains it.

To prove minimality, first observe that the five regular-pentagon directions work for every graph of maximum degree four on at most six vertices. Up to five vertices, place the graph on a subset of the pentagon. At six vertices the connected maximal cases in the table comprise the octahedron and the two graphs with spare degree. One is K₅ with an edge subdivided: insert its subdivision vertex on the edge away from the finitely many crossings. For the other two, the [exact coordinate replay](palette/six_pentagon.py) checks witnesses over Q(√5). Deletion of added edges and translation of components finish the proof.

Now suppose a disconnected graph has at most eleven vertices and each component admits five slopes. If its largest component has ten vertices, the remainder is an isolated vertex. Otherwise all components have order at most nine. In the absence of a K₅ component, all can share the rational palette proved above. In its presence at most six vertices remain, so all can share the pentagon palette. Translating components into disjoint boxes preserves each drawing.

Consequently any graph on ten or eleven vertices requiring six slopes must already contain a **connected** component requiring six. The minimum order without a connectedness or component-wise hypothesis remains between ten and twelve.

## A ten-vertex obstruction must have minimum degree at least three

Every connected ten-vertex graph of maximum degree four having a vertex v of degree at most two admits the palette {∞,0,1,2,3}. If v is a leaf, draw the connected nine-vertex remainder. At its neighbor choose an unused direction and place the leaf sufficiently close along it. All nonincident old segments have positive clearance from the neighbor. If v has two nonadjacent neighbors, delete v and join its neighbors by an edge. The resulting connected nine-vertex graph has maximum degree four. Subdivide that new edge at an interior point avoiding crossings.

It remains to consider neighbors u,w that are adjacent. Delete v and add edges on the remaining nine vertices until the degree bound prevents further additions. The resulting connected graph is one of the maximal representatives above and retains uw. At each of u,w whose degree has reached four, some edge other than uw was added, since its degree immediately after deletion was at most three. Drop one such added edge at each saturated endpoint and restore the vertex v and its two incident edges. This gives a supergraph of the input, so a drawing of every resulting case suffices.

The [extension replay](palette/ten_ears.py) tries all choices of the retained edge and dropped edges. For each, it tries intersecting two distinct palette lines through the endpoints in the certified nine-point drawing. Of the 13,809 cases, 13,319 pass this test. For the other 490 the replay checks separate ten-point integer drawings. In both tests it checks distinctness, edge directions and all nonincident vertices. Run `python3 palette/ten_ears.py` from the problem folder with assertions enabled. Codex generated the replacement drawings by searching finite integer grids. The certificate uses only integer arithmetic and the Python standard library. Its scope is the low-degree cases at order ten.
