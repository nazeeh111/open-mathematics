# When a subquartic graph fits inside a 4-edge-connected quartic graph

Let G be a nonempty connected finite simple graph of maximum degree at most four. **G embeds as a proper induced subgraph of a simple 4-regular, 4-edge-connected graph if and only if**
$$
  4|U|-2|E(G[U])|\ge 4\qquad(\varnothing\ne U\subseteq V(G)).
$$
Equivalently, G is (2,2)-sparse. The condition includes the full vertex set. The host can be chosen K₄-free whenever G is K₄-free, and triangle-free whenever G is triangle-free.

In any such host, every nonempty subset of the embedded copy is proper. Its cut has size exactly the left-hand side, which proves necessity.

## A completion with a cut certificate

Let r be the sum of the degree deficits 4−deg(v). The full-set condition gives r≥4. Give each of these r missing incidences its own label, retaining its vertex. Take 2r copies of G indexed by the vertices of K_{r,r}. Decompose the latter's edges into r perfect matchings: number both sides modulo r and use the index difference as the label. On a layer edge of label i, join the two copies of the vertex bearing deficit label i. Every vertex now has degree four. There is at most one edge between a given pair of layers, so the host is simple, and each copy is induced. Any triangle stays in one copy: two vertices in one layer cannot both connect to a third vertex in another, and three distinct layers cannot form a triangle in a bipartite index graph.

Suppose a nontrivial cut has size less than four. A partially occupied layer has at least one internal crossing edge by connectedness. Thus at most t≤3 layers are partial. If there are both full and empty layers, discard the partial ones from the index graph. The remaining complete bipartite graph has both shore sizes at least r−t, so at least r−t layer edges run between full and empty layers. Indeed a complete bipartite graph with shore sizes a,b has edge connectivity min(a,b): a split shore contributes at least one edge per opposite vertex, and a cut separating two unsplit shores crosses every edge. The t internal edges already counted now give at least r cut edges.

Otherwise exchange the two sides of the cut if necessary so that no layer is full. The nonempty side occupies t partial layers with 1≤t≤3. For each partial set U in its own layer, count the edges leaving it in the full host, including edges going to another partial layer. This is exactly 4|U|−2|E(G[U])|≥4. When these counts are summed, subtract twice the number of interlayer edges with both ends on the occupied side. There are at most floor(t²/4) such edges by simplicity and bipartiteness of the layer graph. The cut therefore has size at least 4t−2 floor(t²/4), which for t=1,2,3 is 4,6,8. This rules out the supposed cut.

If G has a matching covering its degree-four vertices, the host also admits a perfect matching. Use the given matching within every layer. For each unmatched vertex choose one of its deficit labels and match all its copies across the layer matching with that label.

The proper induced criterion extends to disconnected G as well. For each component take a fresh vertex on an auxiliary path, and join it to one vertex with spare degree in the component. This keeps the original union induced. Treat the singletons of the auxiliary path as additional pieces. All pieces satisfy the inequality and the joins among pieces form a tree. A set meeting h pieces spans at most h−1 joining edges, so its budget is at least 4h−2(h−1)≥4. The augmented graph is connected and still has maximum degree at most four. Its new edges are bridges and introduce no triangles. Apply the connected construction and compose induced inclusions. The empty input embeds directly.

## Consequences for slope number

A bound on **connected** K₄-free 4-edge-connected quartic graphs transfers unchanged to every finite union of K₄-free (2,2)-sparse subquartic components. To see the simultaneous-palette assertion, join successive components by single edges, assigning distinct available incidences for the at most two joins in each component. Every component has at least four spare incidences. These bridges preserve K₄-freeness and the degree bound. For a vertex set meeting h components, the old contributions to the sparsity inequality sum to at least 4h. At most h−1 added edges are internal to the set, so its new contribution is at least 4h−2(h−1)≥4. Deleting the joins recovers the original union as a subgraph. Apply the completion theorem to the connected joined graph and restrict its drawing. This yields one palette for all components of the original input.

For the unrestricted problem, ordinary regularization also sharpens the preceding [K₄-free reduction](clique-free.md): take two disjoint copies and join corresponding deficient vertices. Each round adds one to each still-deficient vertex, hence four rounds suffice. The crossing edges form a matching, so every triangle and thus every K₄ stays on one side at each round. Consequently the full problem is equivalent to its restriction to finite unions of **K₄-free simple quartic graphs**. The [Lean regularization certificate](lean/K4Regular.lean) checks clique preservation and the equivalence at fixed slope count within the K₄-free class. For a dense set failing the displayed inequality a proper induced 4-edge-connected completion is impossible. The argument therefore leaves the general 4-edge-connectivity reduction open.

Nazeeh Abdul-Hadi chose the question and conventions. Codex developed the completion proof and its application. The cut argument is a written proof.

Run `python3 regular_completion.py` from this folder to check inducedness, degrees, triangle localization, and four units of integer flow from a root to every other vertex for four finite controls. The general proof above uses cut counting.
