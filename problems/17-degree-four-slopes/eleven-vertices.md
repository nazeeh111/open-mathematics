# Twelve vertices are necessary and sufficient to force six slopes

**Every finite simple graph with maximum degree at most four and at most eleven vertices admits a proper straight-line drawing with five slopes.** For every connected graph in this range except K₅, one fixed palette suffices: the vertical direction and slopes 0, 1, 2, 3. The [twelve-vertex example](README.md) requires exactly six. Thus twelve is the minimum order, including for disconnected inputs, under the drawing conventions of entry 17. The existence of an absolute bound at arbitrary orders remains open.

## Reduction to maximal graphs

The [previous proof](ten-vertices.md) covers orders through ten. On a connected eleven-vertex input, add edges between nonadjacent vertices of degree below four until there is no such pair. A drawing of the resulting supergraph restricts to the input. Its deficient vertices form a clique. Whenever the connected order is at least eight, a nonempty deficient clique can have only the following degree multisets:
$$
(2),\quad (1,3),\quad (2,2),\quad (2,3,3),\quad (3,3).
$$
Indeed, the sum of deficits from four is even. There are at most four deficient vertices, each adjacent to the rest of the clique. Four would constitute an isolated K₄. The possibilities (1,1) and (2,2,2) likewise give isolated components. A connected graph in this order range has no isolated vertex.

## Quartic graphs

If an edge uv has k≥2 common neighbors, then k=2 or 3. Contract uv to x, retaining one copy of each resulting edge. Vertex x has degree 6−k, its k common neighbors now have degree three, and the others have degree four. This connected ten-vertex predecessor has minimum degree three. A maximal completion adds at most k−1 edges by the degree sum. Reverse the operation by deleting up to two edges from every maximal ten-vertex graph of minimum degree at least three, checking the contracted degree pattern, and splitting x with all choices for assigning nonshared neighbors.

Otherwise the four neighbors of any v induce a graph of maximum degree one. They can be paired by two disjoint nonedges. Delete v and insert those edges, giving a simple quartic predecessor. On ten vertices a disconnected quartic graph must be two copies of K₅. Include that predecessor as well as the 59 connected ones. The reverse step replaces any two disjoint edges by paths through one new common vertex. Isomorphism testing leaves 265 connected quartic graphs. This count agrees with the [House of Graphs catalogue](https://houseofgraphs.org/meta-directory/quartic).

## Graphs with deficient vertices

For (3,3), contract the edge between the deficient vertices. With k common neighbors, x now has degree 4−k and those k neighbors have degree three. The total deficit is 2k and k≤2. Completing the predecessor, deleting up to two edges, and reversing the contraction therefore covers every case. Here ten-vertex maximal predecessors with a degree-two vertex must also be included.

The other profiles can be generated directly from smaller maximal graphs:

| Profile | Reduction |
|---|---|
| (2) | If the neighbors of the deficient vertex are nonadjacent, suppress it to obtain a quartic graph. If they are adjacent, delete it to obtain profile (3,3). |
| (1,3) | Delete the leaf. Its neighbor becomes the sole degree-two vertex. |
| (2,2) | The deficient pair is adjacent. If they have different external neighbors, suppress one of the pair, leaving the other as the sole degree-two vertex. If they share their external neighbor, delete both vertices of the pendant triangle. Their common neighbor now has degree two. |
| (2,3,3) | Delete the degree-two vertex. The surviving adjacent deficient vertices both have degree two. |

Each predecessor stays connected, and its deficient vertices still form a clique. Reversing all the table entries gives the low-degree maximal graphs on ten vertices from the complete catalogues on nine and eight. The same operations give all low-degree maximal graphs on eleven vertices. Together with the (3,3) contractions this produces 3,588 deficient constructions, retaining repetitions. Completeness requires that each graph occur at least once.

## Verification

Run these commands from the problem folder with Python assertions enabled:

```sh
python3 palette/eleven_quartic.py
python3 palette/eleven_maximal.py
python3 palette/eleven_lean.py
```

The first two commands regenerate the graphs and verify all 3,853 integer placements. Each check requires distinct points, a permitted normal projection for every edge, and positive endpoint dot product for any nonincident point on its supporting line. The third regenerates the input and checks the coordinate predicate in Lean 4.19.0, with the pinned compiler on PATH. The proof uses native evaluation. The enumeration and its reduction to graph isomorphism remain Python and written mathematics.

For disconnected inputs without a K₅ component, translate the rational-palette drawings into disjoint boxes. If K₅ occurs, the remaining graph has at most six vertices and admits the same five pentagon directions by the [order-six replay](palette/six_pentagon.py).

Nazeeh Abdul-Hadi selected the question and specified the drawing conventions and verification requirements. Codex developed the enumeration, found the coordinates by finite integer lattice search, independently reviewed the graph reductions, and prepared the replays. This finite result makes no claim of historical priority.
