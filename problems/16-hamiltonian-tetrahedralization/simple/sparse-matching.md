# Hamiltonian cones when the nonsimple vertices induce a sparse forest

Let $H$ be the graph induced by the vertices of true edge degree greater than three in a convex 3-polytope $P$. Write $e_H$ for its number of edges and $d(x)$ for the degree in the full polytope. Assume $H$ is a forest and that, for each $x$ in $H$, every facet missing $x$ contains at most one neighbor of $x$.

**Theorem.** Under these assumptions $P$ has a vertex-only Hamiltonian tetrahedralization with a common degree-three apex whenever
$$
12+2\sum_{x\in V(H)}(d(x)-3)>4e_H.
$$
The conclusion also holds without the inequality if there is a triangular facet, a quadrilateral with opposite degree-three corners, or a pentagon with no edge of $H$ and the skeleton is triangle-free.

**Consequences.** The inequality always holds when $H$ is a matching together with isolated vertices, with no bound on the number of its edges or on the exceptional degrees. It holds for any forest of at most seven high vertices: for $k\ge1$ vertices the edge count is at most $k-1$ and the left side is at least $12+2k$. It also holds for forests of arbitrary size if every high vertex has degree at least five. The facet-neighbor condition remains in force in all three cases.

Call a degree-three vertex simple. We first find a simple apex $v$ and a facet at it to color red. In the base disk of facets avoiding $v$, each of the three incident facets supplies a rim chain, between two of the three neighbors of $v$. Color the entire chosen chain red, including its endpoints, and the other rim vertices blue. The shared corner of the two other chains is blue, so there are exactly two rim color changes. No two nonconsecutive vertices of one chain can form a true rim chord: both are corners of one convex facet and its only true edges are its polygon sides. Thus every red-red chord is excluded, and a blue-blue chord would have to join the **strict interiors** of the two blue chains. The blue corner shared by those chains lies on both facets, so it cannot create such a chord even if it is nonsimple. These observations do not require any of the rim vertices to be simple.

## A face that supplies the apex

Every triangular facet has only simple vertices. If a high vertex $x$ were one corner, the other facet at the opposite edge would miss $x$ and contain two of its neighbors. On a triangular facet choose any apex and put the triangle's chain on the blue side. Its strict interior is empty, so all chords are bichromatic.

Now suppose there are no triangular facets. The skeleton is triangle-free: a nonfacial three-cycle would have vertices on both sides, and each corner would need a neighbor strictly on each side by three-connectivity (remove the other two corners). All three corners would then induce a cycle in $H$.

On a square with two opposite simple vertices, use one as apex $v$ and denote its opposite by $r$. Put the square on the blue side. Its only strict chain vertex is $r$, which has just one edge off the square. If this edge ends strictly on either other chain, color that chain red; otherwise either other chain can be red. All chords are bichromatic.

On a pentagon containing no high-high edge, there are at most two high corners. If there are two they are nonconsecutive. Choose the cyclic order $v,u,r,t,w$ so that all high vertices belong to $\{u,w\}$. For two high corners choose their common pentagon neighbor as $v$; for one or none choose the order directly. Thus $v,r,t$ are simple. Give the pentagon the blue color. Write $B$ for the other facet at $vu$ and $A$ for the other facet at $vw$.

No off-pentagon neighbor $s$ of $r$ can lie in $B$. Indeed, $r$ is simple, so the other facet $F$ at $ur$ uses $rs$ at $r$. The facets $F$ and $B$ are distinct: if equal that facet would contain $v,u,r$, three noncollinear corners of the pentagon. If $s\in B$, both facets would contain $u$ and $s$, hence their intersection would be the true edge $us$. The distinct vertices $u,r,s$ would form a three-cycle. This argument uses $u\in B$ and does not require $u$ to be simple. Interchanging ends proves that $t$ has no off-pentagon neighbor in $A$, even for nonsimple $w$. For $B$ to fail as the second blue chain requires a chord from $t$ to its strict interior; for $A$ to fail requires one from $r$ to its strict interior. Their four endpoints alternate on the disk rim in the order $r,t,A,B$, so both chords cannot exist. One color choice works.

It remains to prove one of these squares or pentagons exists. An independent set on a square leaves an opposite pair outside it: if it has size two, the pair consists of the other two corners. Thus a square with no opposite pair of simple vertices contains an edge between two high vertices. Suppose every square lacks an opposite simple pair and every pentagon has a high-high edge. Since each true edge is incident to exactly two facets, the number of squares and pentagons together is at most $2e_H$. Their total contribution to $\sum_F (6-|F|)$ is at most $4e_H$, and all other facets contribute at most zero. But Euler's formula, together with $2|E|=3|V|+\sum_{x\in V(H)}(d(x)-3)$, gives

$$
\sum_F(6-|F|)=12+2\sum_{x\in V(H)}(d(x)-3)>4e_H.
$$

This contradiction supplies the required face.

## Coloring the interior

The two monochromatic rim runs are paths since every chord is bichromatic. First color the interior high vertices, one tree of their induced forest at a time. Trees have no edges to previously colored interior high trees. Neighbors on the rim, including nonsimple ones, count with their actual colors.

Every interior high vertex has at most one red rim neighbor because the red facet misses it. Call it *pivotal* if it has a red rim neighbor and at least two blue rim neighbors. All three facets at $v$ miss this vertex. A neighbor at the corner shared by the two blue chains would consume both blue-facet slots. Its two blue neighbors must therefore lie one in the strict interior of each blue chain. A red neighbor at either red endpoint would repeat a blue facet, so it lies strictly in the red chain.

There is at most one pivotal vertex in any tree of interior high vertices. Otherwise let $x,y$ be two such vertices and take the tree path between them. Every vertex of this path lies strictly inside the disk. Partition the rim into three disjoint connected arcs, each containing the strict interior of one chain, by assigning the three corners cyclically. Contract those arcs to a triangle. The branch set for $x$ is the interior path with its last vertex $y$ omitted; the fifth branch set is $\{y\}$. Both branch sets have edges to every rim arc from the original $x$ and $y$, respectively, and the last path edge joins them. These five connected sets are pairwise disjoint, giving a forbidden $K_5$ minor of the disk graph.

Root each interior high tree at its pivotal vertex, if present, or anywhere otherwise. Process parents before children. A vertex with at least two blue rim neighbors receives red. It has at most one red rim neighbor if it is the root; if it is not the root it has none, since it is not pivotal. The parent is its only possible earlier interior neighbor. A vertex with at most one blue rim neighbor has at most one of each rim color. Give it the color opposite its parent, or either color at a root. Thus every high insertion adds at most one earlier edge of its own color.

Finally insert all still uncolored vertices in arbitrary order. Each has degree three, so some color occurs at most once among its earlier neighbors. Every insertion throughout this procedure preserves a forest of monochromatic edges. The [two-color disk criterion](README.md#a-disk-criterion-with-prescribed-contacts) now triangulates the disk with a spanning triangle path. Coning this triangulation at $v$ yields the claimed tetrahedralization.

## Examples and verification

For arbitrarily large $k\ge2$, start with a bipyramid on a strictly convex planar $3k$-gon. Retain rim vertices whose indices are 0 or 1 modulo 3, and truncate every other original vertex in a sufficiently small disjoint neighborhood. The retained vertices still have degree four and induce $k$ disjoint edges. Every new vertex on a cut edge has degree three. A new neighbor of a retained $x$ is on its edge to one truncated original neighbor $z$; its only incident facet missing $x$ is the cut facet at $z$. That facet contains no second neighbor of $x$. At most one untruncated neighbor of $x$ remains. This proves the facet condition and yields examples with arbitrarily many adjacent pairs of nonsimple vertices.

Run `python3 simple/sparse_matching.py` from the problem folder. The [constructor and checker](sparse_matching.py) search simple apices and incident facets, verify every rim chord, and root and color each interior high tree, and verify every earlier-neighbor bound. The two default fixtures partially truncate an integer hexagonal bipyramid. One retains a matched pair and an isolated third high vertex; the other retains three consecutive high rim vertices, inducing a two-edge path. For each, the checker reconstructs the 27-vertex hull from exact coordinates, checks the forest and facet-neighbor conditions and the curvature inequality, and verifies a 42-tetrahedron path. The constructor also accepts a JSON file of cyclic true facet lists.

Nazeeh Abdul-Hadi selected the universal vertex-only question and required an all-mesh standard for counterexamples. OpenAI Codex developed and checked the tree-coloring and curvature arguments. The unbounded existence theorem and the geometry remain outside the existing [Lean forest-extension verification](../lean/ForestColor.lean).
