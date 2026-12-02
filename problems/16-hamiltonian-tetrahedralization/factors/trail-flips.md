# A monotone lower bound on the number of forward flips

For a connected finite multigraph $G$, let $w(G)$ be the minimum number of **repeated edge traversals** in a spanning walk. Each traversal of an edge after its first contributes one. Vertices can be revisited freely. A single vertex allows the empty walk. Parallel edges are distinguished. Use $w_0$ for the version with coinciding endpoints, allowing the empty walk on a singleton.

For a geometric 2-to-3 flip on any vertex-only tetrahedralization, let $D$ denote the old dual, $uv$ its removed adjacency, and $D'$ the new dual. Then
\[
 w(D')=w(D/uv)\in\{w(D),w(D)-1\}.
\]
The same identity holds for $w_0$. The value decreases exactly when some optimal old walk traverses $uv$ twice. In particular, **every flip sequence from a given mesh to a Hamiltonian mesh uses at least $w(D)$ forward flips**, however many reverse flips or intermediate meshes are allowed. A Hamiltonian cycle gives the corresponding bound from $w_0(D)$. On a simplicial hull the [fixed-apex Steiner cost](../simple/steiner-cost.md) computes $w$ on each pulling dual.

## Parity and contraction

A spanning walk specifies a connected spanning edge multiset with at most two odd vertices. Conversely an Euler traversal of any such multiset gives a spanning walk. For the closed version require no odd vertices. The objective on the multiset is the sum over used edges of their multiplicity minus one. An optimum uses every edge at most twice, since removing two of three or more copies preserves connectivity and parity.

Contracting a connected subgraph and dropping its internal edges projects a walk to a spanning walk of no larger repeat cost. Suppose the subgraph is a triangle. Lift the exterior edges of an optimal quotient multiset on their original labels. If the contracted vertex has odd degree, choose one triangle vertex to have final odd degree. Otherwise prescribe even final degrees throughout the triangle. The required parity corrections there have even sum. Use the whole triangle for the empty correction, or a two-edge path between the specified pair when two corrections are required. This connects the triangle with no repeated internal edge and preserves the quotient repeat cost. Thus triangle contraction leaves $w$ and $w_0$ unchanged. This is the parity-filling property of a collapsible subgraph. [Construction and reference](collapsible.md)

Contracting the new three-cell dual triangle and contracting the old two-cell edge yield the very same exterior multigraph, since the flip preserves all six boundary triangles of its local bipyramid. To lift an optimal quotient multiset through the old edge, prescribe the endpoint parities as above. The two residual parities agree. Use one copy of $uv$ when both residual parities are odd, two when both are even. The cost rises by at most one. This proves the formula. If an optimal old walk doubles $uv$, dropping it saves one. Conversely, if contraction decreases the cost, this lift of a quotient optimum necessarily uses the extra traversal and gives an optimal old walk doubling $uv$.

Equivalently the two ends of an improving flip edge lie in different components for **some** optimal odd-multiplicity subgraph in the component formula. If an optimal multiset doubled an edge within one such component, both copies could be removed while preserving parity and connectivity. In the other direction, any edge between components can be chosen for the spanning tree of components used in the optimal lift. This criterion identifies which admissible forward flips strictly improve the bound; a particular minimizing edge set need not expose every improvement.

## Scope

A reverse flip cannot lower this cost. Summing the possible decreases along a sequence proves the forward-flip bound. Zero cost means a spanning trail. In a graph of maximum degree three, a shortest spanning trail with free ends can be trimmed to a Hamiltonian path. For general tetrahedron duals of maximum degree four, a trail can revisit cells. The [uniform sink family](trail-sink.md) has zero cost even where its longest path covers a vanishing fraction of the mesh. The [patch family](patch-family.md) instead attains the forward-flip lower bound in the search for actual Hamiltonian paths.
