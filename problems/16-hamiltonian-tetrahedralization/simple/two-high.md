# Two vertices may have arbitrary degree

**Theorem.** Every convex three-dimensional polytope in which at most two vertices have degree greater than three admits a vertex-only tetrahedralization with a Hamiltonian face-adjacency path. All its tetrahedra can share a common apex of degree three. The number of vertices, the two exceptional degrees, the facet sizes and the realization are unrestricted.

The [one-exception theorem](one-high.md) includes the simple case, so suppose exactly two vertices $x,y$ have degree greater than three. Degree refers to the true edge graph of the polytope. We construct a cone from a simple vertex $v$ using the [two-color disk criterion](README.md#a-disk-criterion-with-prescribed-contacts). The facets avoiding $v$ form its base disk. Its boundary, called the rim, has a chain in each of the three facets incident to $v$. The chains meet at the three neighbors of $v$. By a rim chord we mean a true disk edge between nonconsecutive rim vertices.

Color all vertices of one rim chain red, including its endpoints, and all other rim vertices blue. Both color runs are nonempty: the corner shared by the other two chains is blue. If every chord is bichromatic, the rim vertices of either color induce a path. A vertex strictly inside the disk can now be assigned either color for which it has at most one already colored neighbor. This preserves the property that the monochromatic edges form a forest. Once the exceptional vertices have colors, all remaining vertices are simple and can be colored in any order by this rule. The two rim transitions and the forest give the Hamiltonian triangle path in a triangulation of the disk, hence the required tetrahedralization.

No chord can join two vertices of one rim chain, since a true edge between corners of a convex polygonal facet is a side. Thus, with one full chain colored red, a monochromatic chord would have to join the strict interiors of the other two chains. Their shared blue corner belongs to both facets, and their two other corners are red.

## When a facet contains two neighbors of an exceptional vertex

Suppose a facet $C$ avoiding $x$ contains at least two of its neighbors. Choose one simple such neighbor $v$ as apex (only $y$ could be nonsimple), and let $z$ be any other. The facets $A,B$ through $vx$ have $x$ as their shared rim corner. Use the $C$-chain as the red run.

If $z$ lies strictly inside the $C$-chain, the true edge $xz$ is a rim chord, separating the strict $A$-chain from the strict $B$-chain within the disk. A chord between them would cross $xz$. Moreover, a vertex strictly inside the disk cannot have neighbors in both strict chains: its two incident edges to such neighbors would form a path between the two sides disjoint from $xz$. If $z$ is an endpoint of the $C$-chain then $vz$ is an edge. The facet through $vx$ and $vz$ contains $x,v,z$ and all three edges of their triangle, so it is triangular. Its rim chain has empty strict interior. The same two conclusions follow. In both cases every chord is bichromatic.

The vertex $x$ is already blue. If $y$ is on the rim, or has at most one rim neighbor of either color, the coloring finishes. Otherwise $y$ lies in the disk interior and has at least two blue rim neighbors. All its blue neighbors are on one of $A,B$: the strict chains cannot both have such neighbors, and the only remaining blue corner is $x$, which belongs to both. We have found a facet $C'$ containing $x$, avoiding $y$, and containing two neighbors of $y$. Repeat the preceding choice with $y$ in the role of $x$ and $C'$ in the role of $C$. At least one of those neighbors is simple, and we choose it as the new apex. This time $x$ lies on the red chain and $y$ at the blue corner. The separation proof handles all chords and the simple interior vertices extend the coloring. This also proves the case in which the original assumption holds with $x,y$ interchanged.

## When every facet missing an exceptional vertex contains at most one of its neighbors

Call this the sparse case. We first show that it is enough to find a simple apex and a choice of red chain making all chords bichromatic. If only one exceptional vertex is strictly inside the disk, its red facet avoids it, so it has at most one red rim neighbor; color it red. The same works for two nonadjacent interior exceptions. If both are inside, are adjacent to each other, and one has no red neighbor, give the other red first and then give red to the first. If one has at most one blue neighbor, color it blue and the other red.

The only remaining possibility is that both adjacent interior vertices have at least one red and at least two blue rim neighbors. Each incident facet at $v$ avoids both exceptions and contains at most one neighbor of either. Consequently each exceptional vertex sees exactly one neighbor in the strict interior of each chain. Indeed, a blue neighbor at the shared blue corner uses the slots on both blue facets and precludes a second blue neighbor. Two blue neighbors therefore use the strict interiors of both blue chains, and a red neighbor cannot be at either endpoint of the red chain since that would repeat a blue facet. Partition the rim into three disjoint connected arcs, putting each chain's strict interior in its own arc and assigning the three corners cyclically. Contract the arcs to obtain a triangle. The two distinct interior vertices are joined to all three vertices of this triangle and to one another. This gives a $K_5$ minor of the planar disk graph, a contradiction.

### Finding the rim coloring

In the sparse case every triangular true facet has three simple vertices. Otherwise the other facet at the edge opposite an exceptional corner avoids that corner and contains two of its neighbors. If there is a triangle, choose one of its vertices as apex and put its chain on the blue side with either adjacent chain. The triangle's rim chain has no strict interior, leaving no possible monochromatic chord.

If there is no triangular facet, the graph is triangle-free. Otherwise a nonfacial three-cycle has vertices strictly on both sides in the spherical embedding. Each corner must have a neighbor on both sides, since deleting the other two corners cannot disconnect the three-connected polytope graph. All three corners would have degree at least four.

Let $d_x,d_y$ be the exceptional degrees. Euler's formula and the sum of degrees give
$$
\sum_F(6-|F|)=4|E|-6|V|+12=2(d_x+d_y).
$$
If every square and pentagon contains an exceptional vertex, all facets avoiding both contribute at most zero. Each facet meeting an exceptional vertex contributes at most two, and the total count of such incidences is $d_x+d_y$. Equality thus requires that every facet meeting an exception is a square, no facet contains both exceptions and all other facets are hexagons. In particular there is a square with three simple vertices. In all cases there is therefore a square with at least three simple vertices or a pentagon all of whose vertices are simple.

On such a square choose a simple $v$ with simple opposite corner $r$. Make the square one of the blue facets. Its chain has only one vertex $r$ in its strict interior. That vertex has only one edge besides its two square sides. If it goes to the strict interior of either other chain, choose that other chain red. Otherwise choose either other chain red. This leaves no monochromatic chord.

On a fully simple pentagon take any apex $v$ on it and write its rim chain in order as $u,r,t,w$. Let $B$ be the other facet at $vu$ and $A$ the other one at $vw$. There cannot be a chord from $r$ into the strict $B$-chain. To prove this, let $F$ be the facet across $ur$ from the pentagon. It contains the unique nonside edge $rr'$ from $r$ and the unique nonside edge $uu'$ from $u$, because both vertices are simple. Here “nonside” means off the pentagon. The intersection $F\cap B$ is the edge $uu'$. Thus if $r'$ were on $B$ it would be $u'$ (it cannot be $u$, a pentagon neighbor of $r$). The edges $ur,rr',uu'$ would form a triangle, contradicting triangle-freeness. In the same way $t$ has no chord into the strict $A$-chain.

If $B$ is blue with the pentagon, the only remaining possible monochromatic chord goes from $t$ into the strict $B$-chain. If $A$ is blue instead, it goes from $r$ into the strict $A$-chain. These two chords cannot both exist: their four endpoints alternate around the rim in the order $r,t,A,B$. One of the two colorings therefore works. This finishes the sparse case and the theorem.

## Reproduction and verification scope

The [constructor](two-high.py) reads cyclic true facet lists. It tries each simple apex and each of its three red facets, checks every rim chord, and tries the two possible orders and colors of as-yet uncolored exceptional vertices. The proof guarantees a successful choice. The remaining extension and the tetrahedron ordering use the disk constructor. The [fixture checker](two-high-check.py) independently recovers supporting facets from integer coordinates and checks facet triangulations, path adjacency, nondegeneracy and exact volumes.

```sh
python3 simple/two-high-check.py
```

The eight-vertex example from a cut triangular bipyramid exercises the first case and yields seven cells. Truncating four vertices of an octahedron gives two 18-vertex sparse examples, with the two retained octahedron vertices adjacent or opposite; the constructor produced 24 cells on each. For further combinatorial replay, stream plantri ASCII rotations to `python3 simple/two-high-check.py --plantri`.

The existing [forest-coloring formalization](../lean/ForestColor.lean) verifies a greedy extension once the earlier-neighbor bound is supplied. The apex selection, planar obstructions, full two-exception theorem and geometric coning above remain outside the Lean verification. Nazeeh Abdul-Hadi selected the unrestricted problem and required the all-mesh standard for counterexamples. OpenAI Codex developed the two-exception proof and implemented and checked the constructor. No priority claim is made.

A further replay of the optional plantri check at orders 6 through 11 verified respectively 1, 2, 14, 33, 153 and 443 labeled-by-input representatives with exactly two nonsimple vertices (646 total). The proof covers arbitrary orders.
