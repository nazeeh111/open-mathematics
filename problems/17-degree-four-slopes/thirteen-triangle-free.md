# Five common slopes for the thirteen-vertex triangle-free quartic graphs

Every connected simple triangle-free 4-regular graph on thirteen vertices has a proper straight-line drawing in the five directions ∞, 0, 1, 2, 3. The [certificate file](palette/thirteen-triangle-free.jsonl) gives the edges and integer coordinates for all 31 isomorphism classes. Translations into disjoint boxes preserve the palette, so the same directions work for arbitrary finite unions of these graphs.

These cases lie in the odd-order class left by the [matching reduction](matching-reduction.md). They have no perfect matching. They are all 4-edge-connected: a cut of size two would give 2s−1 internal edges on its smaller shore of size s≤6, impossible in a triangle-free graph by Mantel's bound ⌊s²/4⌋. All cuts have even size by quartic regularity.

**Sharp consequence.** Five is the least uniform bound for triangle-free quartic graphs in which every connected component has at most thirteen vertices. For components through order twelve the [earlier catalog](twelve-vertices.md) supplies the same rational palette (the sole small connected exception K₅ contains triangles). For order thirteen apply the present certificates. For necessity use the [incompatibility of the four-slope palettes of K₄,₄ and the five-crown](bipartite-palettes.md). Their disjoint union belongs to this class and requires five. The sharpness witness has components of orders eight and ten. These arguments do not determine the minimum slope number of each individual thirteen-vertex graph.

There is a related exclusion for a seven-slope search. Allow any component of maximum degree at most four through order twelve, including K₅, as well as the 31 graphs above. Their arbitrary disjoint unions share six directions. The linear map (x,y)↦(x,2y−3x) carries the common five-palette into {∞,0,±1,±3}, and [K₅ admits that six-palette](six-directions.md). The [length-four path extension](long-paths.md) also allows arbitrarily many sufficiently subdivided links among these components, subject to the degree bound.

## Exhaustion by reversing a split

Remove any vertex v of an input graph G. Its four neighbors were independent because G has no triangle. Every component of G−v has an even positive number of incident edges to v: sum its old degrees and subtract twice its internal edge count. Thus there are at most two components. Pair the four neighbors and add the two resulting edges. With two components, each contains two neighbors and a cross-component pairing makes the resulting graph connected. With one component any pairing works. The predecessor is simple, connected, quartic, and has twelve vertices.

Conversely, take a connected quartic predecessor and two disjoint edges. Remove them and join their four ends to a new vertex. Exhaustion requires exactly two triangle tests. The four ends must induce just the two selected edges in the predecessor, and every predecessor triangle must use at least one selected edge. The first condition forbids any triangle through the new vertex. The second forbids all other triangles. Connectivity persists because each deleted edge has a two-edge replacement path. These tests can therefore be applied to all pairs in the [twelve-vertex enumeration](palette/twelve_quartic.py).

## Reproduction and scope

From the problem folder run:

```sh
python3 palette/thirteen_triangle_free.py
python3 palette/thirteen_triangle_free.py --regenerate
python3 palette/thirteen_triangle_free_lean.py
```

The first command checks the shapes of the graphs, nonisomorphism, and every integer drawing. It checks distinct vertices, allowed directions, and that any collinear third vertex lies strictly outside the edge. As an independent catalog-size comparison, the genreg tabulation lists 31 connected quartic graphs on 13 vertices of girth at least four. [House of Graphs quartic catalog](https://houseofgraphs.org/meta-directory/quartic)

The second command additionally regenerates the twelve-vertex predecessors, checks that every eligible extension is isomorphic to a certificate graph, and checks that every certificate graph occurs. The third command uses Lean 4.19.0. Its [checker](lean/ThirteenCoordinates.lean) verifies all 31 integer drawings by kernel reduction. The graph enumeration, coverage proof and sharpness argument have separate evidence. Witness coordinates were found by backtracking on a lattice with the five allowed directions; coverage and the final checks are independent of the success rate of that search.

Nazeeh Abdul-Hadi selected the unrestricted question, drawing conventions and verification criteria. OpenAI Codex generated and checked the certificates and supplied the reduction argument. This finite result leaves arbitrary component orders open. A literature recheck on 3 December 2026 found the ordinary degree-four slope-number question stated as open in [Pilatte's introduction](https://jocg.org/index.php/jocg/article/download/3104/2840/8452) and found no later resolution.
