# Exact minimum sizes with and without a Hamiltonian path

For every integer $k\ge0$ the [strip family](seven-family.md) has $n=23+2k$ vertices. In **every** convex realization, its smallest vertex-only tetrahedralization is unique, has $n+4$ tetrahedra, and has no Hamiltonian dual path. Its smallest vertex-only tetrahedralization **with** such a path has exactly $n+5$ tetrahedra. This comparison ranges over regular and nonregular meshes. It separates minimum size from Hamiltonian existence on the family attaining the seven-interior-edge boundary obstruction.

## Why every minimum mesh is forced

Write $K_0$ for the seed boundary and $K_k$ for its enlargement. In the seed, the strip consists of two rows with poles 0 and 7 and rim path $1,3,6$. For $k>0$ the enlarged path is $1,3,w_1,\ldots,w_{2k},6$. Every vertex on it between 1 and 6 has exactly the two poles and its two rim neighbors as its boundary neighbors.

The exhaustive [seed edge-cover calculation](minimum_seed.py) shows that the only set of at most seven missing pairs which extends every boundary triangle of $K_0$ to a four-clique is
$$
D=\{\{7,j\}: j\in\{0,2,5,10,19,20,22\}\},
$$
and [Lean 4 verifies uniqueness](../lean/SeedCover.lean) for the encoded seed facets.

Take any tetrahedralization of $K_k$'s convex realization with at most seven interior edges. Send every $w_j$ to 3 and fix the seed vertices. Every boundary edge maps to a seed boundary edge or collapses. The sum of boundary triangles over $\mathbb F_2$ maps to the seed boundary chain: on each row exactly the two triangles over rim edges $1,3$ and $w_{2k},6$ survive when $k>0$. The sum of the mesh tetrahedra therefore gives, under the simplicial map of augmented clique complexes, a mod-two filling of the seed boundary. An augmented pair set admitting a filling must complete every boundary facet to a four-clique. Hence all seven pairs of $D$ must be images of distinct interior edges. None contains 3. An interior edge incident to a $w_j$ could only give a pair incident to 3 or collapse. There is no budget left for such an edge. All interior edges consequently equal $D$ on the old labels.

In the augmented seed graph every four-clique consists of vertex 7 and one boundary triangle avoiding it; this is checked directly from the [pinned seed](seven_edges.py). In the expanded graph, a clique using only old vertices can only be one of these cliques, since expansion deletes the old edge $3,6$ and adds no pair on old labels. For a four-clique containing a $w_j$, its other three vertices must be chosen from the two poles and the two rim neighbors. The rim neighbors are nonadjacent, so both poles and exactly one consecutive rim neighbor must be used. Thus all possible cells are exactly those of the pulling cone at 7. That cone fills the polytope, so deleting any of its cells would leave its open interior uncovered. This proves uniqueness, existence, and the cell count $n-3+7=n+4$.

In the seed cone dual, deleting the cells on base facets 12 and 23 leaves four components, as the [seed computation](minimum_seed.py) checks. In the expanded cone, the two consecutive cells on base facets 1 and 4 are replaced by a longer chain with the same two outside neighbors. Neither deleted cell belongs to that chain. The four components therefore persist. Deleting two nodes of a spanning path leaves at most three path components, so the unique minimum mesh cannot have such a path.

## A Hamiltonian mesh with one more cell

Use the [28-cell seed repair](seed-repair.md) in the chamber around the edge joining 7 to 10. Its pentagonal rim is $4,8,12,15,13$. All of its bounding triangles survive the enlargement. The same local replacement is valid in every enlarged realization: the cone at 7 has the same five cells around this edge, and the boundary edges and separating triangles in the proof of chamber convexity persist. The surgery leaves the two strip cells and their external faces untouched. Thus the dual of the enlarged repair is obtained from the repaired seed dual by subdividing the adjacency between the two degree-two strip cells with $2k$ extra vertices. More explicitly, retain the first and last cells of the longer chain as their representatives. All other adjacencies agree.

Subdividing an edge incident to a degree-two vertex of a traceable graph preserves traceability. If the spanning path uses the edge, replace that step by the subdivided chain. If it omits the edge, the degree-two vertex is an endpoint. Extend that endpoint along the new chain, stopping just before the other old endpoint of the subdivided edge. Both constructions visit every new node once. The repaired mesh therefore has a Hamiltonian path and $28+2k=n+5$ cells. The uniqueness and cut obstruction above exclude all smaller sizes. The theorem concerns these particular convex types; each one meets the unrestricted Hamiltonian existence conjecture.

Nazeeh Abdul-Hadi selected the universal problem and required exclusions to cover all admissible meshes. OpenAI Codex derived the rigidity and lifting arguments and carried out the finite checks. The geometric and chain-map steps are written proofs.
