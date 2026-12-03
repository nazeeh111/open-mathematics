# Simultaneously excluding four-cliques and small edge cuts

**The slope number is bounded on all finite simple graphs of maximum degree four if and only if it is bounded on finite unions of simple, K₄-free, 4-regular, 4-edge-connected graphs.** The bound on the restricted class must apply to the whole union. A counterexample family to boundedness can therefore be sought within this intersection. The existence of the bound remains open.

By the [four-edge-connectivity reduction](four-edge-connected.md) it suffices to bound unions of simple quartic 4-edge-connected graphs. We show how a bound on the intersection supplies such a bound.

## What survives clique removal

For a component G let b(U)=4|U|−2|E(G[U])|. Initially every proper nonempty vertex set has b(U)≥4, because this is its cut size. Apply the three forward operations of the [K₄-removal proof](clique-free.md) separately in each component, saving isolated K₅ components as there. Each operation preserves connectedness and the lower bound on *proper* nonempty sets:

- For a clique contraction, lift a set containing the contracted site by replacing it with the four corners. The extra three vertices and six internal edges cancel in b. A set avoiding the site is unchanged.
- For a double attachment, the operation deletes a,b and adds wc,wd on the surviving triangle. If neither new edge is internal to U, use the unchanged U as preimage. Otherwise U contains w and m of c,d, where m is 1 or 2. Add a,b to the preimage. Their mutual edge, both their edges to w and their 2m edges to the selected corners, less the m new edges, give 3+m additional internal edges before reduction. Thus the old budget equals the new budget plus 2−2m, at most the new budget.
- For a triple attachment, if both tips lie in U, enlarge by the three deleted core vertices. This adds eight net internal edges and three vertices. The old budget equals the new budget minus four. Otherwise use U unchanged.

Each lift of a proper set remains proper. On the full vertex set the deficit starts at zero and increases by zero, two, or four respectively. Hence a residual component with total deficit at least four satisfies the induced-completion criterion on *every* nonempty set. Its host is simple, K₄-free, quartic and 4-edge-connected by the [sparse completion theorem](regular-completion.md). At deficit zero the residual graph itself belongs to the target class.

## The two remaining missing incidences

At deficit two there has been exactly one double attachment, with only clique contractions elsewhere. That double attachment created two adjacent degree-three vertices c,d. A later clique contraction containing only one preserves their adjacency and transfers the deficit to the contracted vertex. It cannot contain both: the resulting graph would have a sole degree-two vertex x. Its complement is nonempty (x has two distinct neighbors), and the budget there would be 2−4+2 deg(x)=2. This contradicts the proper-set bound.

Double the existing edge between the two degree-three vertices. The resulting loopless multigraph T is quartic and 4-edge-connected. For any cut choose a side containing at most one of the two vertices. Its induced edge count has not changed, so the cut size equals its original budget, at least four. The simple support of T is the desired K₄-free residual graph.

Start a region W with the two endpoints of the doubled edge. Its boundary has four edges. Grow it by either of two rules:

1. If an outside vertex has two or more edges into W, absorb it. A proper enlargement has boundary at least four and therefore absorbs exactly two incidences. Its boundary stays four. If the last vertex is absorbed, finish with the whole region.
2. Otherwise the four outside endpoints are distinct. If three of them form a triangle, absorb all three. Each has one edge into W and two within the triangle. The boundary changes by 3·4−2(3+3)=0.

When the process stops properly, contract W to x. The quotient is simple and quartic, and every cut lifts to T. Its outside vertices induce a K₄-free graph. A four-clique through x would require three pairwise adjacent outside endpoints, which would have triggered the second rule. Thus this quotient belongs to the target class.

The region has pathwidth at most six. Use bags consisting of the earlier boundary vertices and the entire incoming batch. There are at most four earlier boundary vertices and at most three new vertices. As in the single-vertex growth proof, each edge is covered and each vertex remains present while it has a future neighbor. If the entire graph is absorbed, the bounded-treewidth palette suffices directly. Otherwise the four boundary edges have distinct outside endpoints, and no inside endpoint accounts for more than two. The starting pair had two each; any new vertex in a proper singleton step has two remaining, and each new triangle vertex has one. Old boundary counts can only decrease. The [four-port placement and filling proof](four-edge-connected.md) therefore applies with the same port cases and a larger absolute width constant.

## Assembling the implications

Take a single drawing of the union of the sparse hosts, the zero-deficit components and the proper quotients. Under the stated hypothesis they share at most k directions. Recover the positive-deficit residual components as above. With at most one absorbed region per quotient, the four-port construction costs O(k²) directions across the whole input. Add the bounded-width cases and the saved K₅ palette. The clique-removal reconstruction bounds the original union of quartic 4-edge-connected graphs by a function of this number, independent of the number of reductions. The first reduction then covers the full class. The reverse implication is by inclusion.

Run `python3 triangle_absorption.py` for exact controls requiring one through four successive triangle batches before reaching the K₄-free host. [ProperBudgets.lean](lean/ProperBudgets.lean) checks the budget arithmetic in Lean 4.19 with Std. The preservation of the graph invariants, the coverage of the cases, and the geometry use written proofs. Nazeeh Abdul-Hadi selected the question, conventions and verification criteria. Codex derived the combined reduction and independently reviewed its cut and port cases.
