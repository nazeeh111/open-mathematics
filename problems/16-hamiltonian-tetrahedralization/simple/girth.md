# A Hamiltonian cone from short facet boundaries

Let the skeleton of a convex 3-polytope be the simple graph of its vertices and true edges. Its girth is the length of a shortest cycle, including cycles that do not bound facets. Each of the following hypotheses guarantees a vertex-only tetrahedralization with a Hamiltonian path in its triangular-face adjacency dual, for every convex realization.

* The skeleton has girth at least five, with arbitrary facet sizes.
* The skeleton is triangle-free and each facet has four or five sides. In this case **any vertex of degree three** can be the common apex.

More locally, take any proposed apex $v$ and let $b$ be the length of the rim of its disk of facets avoiding $v$. The construction works when the skeleton is triangle-free and $b\le9$, or when its girth is at least five and $b\le13$. These local criteria allow an apex of any degree.

## Coloring the disk

In the disk of facets avoiding $v$, the rim forms a simple cycle. Its length is the sum of $|F|-2$ over the facets $F$ incident to $v$, since deleting the two sides incident to $v$ leaves one chain from each facet. It suffices to color all disk vertices using two colors so that the monochromatic edges form a forest and exactly two rim edges change color. The disk criterion then constructs a spanning path through the triangulated facets, and coning its triangles from $v$ gives the required tetrahedra. [Disk criterion and geometric construction](README.md#a-disk-criterion-with-prescribed-contacts)

Keep all rim vertices. Repeatedly set aside a strict interior vertex of degree at most three in the remaining graph, until none can be set aside. All remaining interior vertices have degree at least four. Once the remaining graph has its coloring, restore the deleted vertices in reverse order. At restoration, at least one color occurs on at most one of the already colored neighbors. Giving the vertex that color attaches it to at most one old vertex of its color, preserving the forest. Rim colors persist throughout.

Let $I$ be the number of interior vertices remaining, $c$ the number of chords of the rim, and $t$ the number of edges from the rim to remaining interior vertices. We use the following count for a girth bound $g\in\{4,5\}$. If $e$ is the number of remaining edges, then
\[
 4I+2b+2c+t\ \le\ 2e
 \ \le\ \frac{2g(I+b-1)-2b}{g-2}.
\]
The lower bound sums vertex degrees. For the upper bound, the outer face has length $b$. In a connected embedding every bounded face has a boundary walk containing a simple cycle and thus has length at least $g$, even when a bridge occurs twice in the walk. Euler's formula then gives the inequality. In a disconnected embedding one can join components by auxiliary edges inside their common faces until connected, keeping the outer rim. Each added edge joins two previously separate components and creates no cycle. The resulting connected graph has the same vertex set, at least as many edges and the same girth bound, proving the upper estimate for the original graph. Rearranging gives
\[
 t+2c\ \le\ \frac{2b-2g-2(g-4)I}{g-2}.
\]

For $g=4$ and $b\le9$, this gives $t+2c\le5$, and in fact at most four. For $b$ odd the numerator of the upper bound for $2e$ simplifies to the odd integer $4I+3b-4$, so evenness of $2e$ improves the bound by one. For $g=5$ and $b\le13$, if $I\ge1$ the right hand side is at most $14/3$, again giving $t+2c\le4$.

Under either hypothesis, if $I\ge1$ there can only be one remaining interior vertex. For $I=2$ their degrees demand at least six edges to the rim since they share at most one edge. For $I\ge3$ the interior graph is simple, planar and triangle-free, so it has at most $2I-4$ edges. This bound also holds for a forest or disconnected graph on at least three vertices, by the forest edge count or the planar girth bound after joining components. Summing the interior degrees would require $t\ge 4I-2(2I-4)=8$. For a lone vertex the degree requirement gives $t\ge4$ and therefore $c=0$. Color one rim vertex and the lone interior vertex red, and all remaining rim vertices blue. The blue run is a path, the red vertices span at most one edge, and there are two color changes.

If $I=0$, the rim and its noncrossing chords form a polygon dissection. Counting its $c+1$ bounded faces gives $b+2c\ge g(c+1)$, hence $c\le2$ in both local criteria. Without chords choose any two distinct rim edges as the color changes. With one or two chords the bounded faces, joined across the chords, form a path. Choose a rim edge from each terminal face as the two color changes. Every chord separates these two marked edges. Its endpoints therefore lie on opposite runs of the colored rim, making the chord bichromatic. The monochromatic subgraph consists of the two paths on the rim. This finishes the local result.

## Finding an apex

A triangle-free planar polyhedral graph has average degree less than four and minimum degree at least three, so it has a degree-three vertex. When all its facets are quadrilaterals or pentagons, each such vertex has rim length at most $3(5-2)=9$.

For girth at least five an averaging argument also bounds the facet lengths needed at one apex. Assign a vertex $v$ curvature $1-\deg(v)/2+\sum_{F\ni v}1/|F|$. Summing gives $V-E+F=2$. A vertex of positive curvature exists, and its degree must be three since $1-d/2+d/5<0$ for $d\ge4$. Write its three facet lengths as $a\le b'\le c'$. Their reciprocals sum to more than $1/2$, so $a=5$. If $b'=5$ then $c'\le9$. If $b'=6$ then $c'\le7$. Larger $b'$ cannot work since $1/5+2/7<1/2$. Thus this apex has rim length at most $5+5+9-6=13$, proving the first global assertion.

The hypotheses bound the girth of the whole skeleton. Quadrilateral or pentagonal facial boundaries alone can leave separating triangles elsewhere. The unrestricted question remains open. [Open Problems Project, problem 29](https://topp.openproblem.net/p29)

Nazeeh Abdul-Hadi selected the universal problem and its vertex-only, all-mesh standard. OpenAI Codex developed the peeling and curvature argument using the earlier facet-disk criterion.


## Reproducing the construction

Run `python3 girth.py input.json` on cyclic facet lists of a convex 3-polytope with integer labels. An optional `--apex` tests a specified vertex. The output lists the tetrahedra in path order. Run `python3 check_girth.py` for the exact-coordinate fixtures. These include a nonsimple hull made from two dodecahedra, an example in which a lone interior vertex survives peeling, a hull with a separating square, and octagonal caps with square bands. The 232-vertex separating-square hull has no apex of rim length at most nine. The constructor finds one of rim length eleven and certifies a path on 449 cells. The checker reconstructs the polygon triangulations, checks edge incidences and noncrossing diagonals, and checks exact hull supports, volumes and successive shared triangles.

The [Lean 4.19 calculation](../lean/GirthDisk.lean) verifies the two short-rim counts from the degree and plane-graph inequalities, and classifies the positive-curvature triples with all entries at least five. The [separating-square proof](separating-squares.md) permits arbitrary four-cycles when all true facets have at least five sides. A [second curvature argument](two-large.md) allows squares and up to two arbitrarily large facets. The planar and geometric arguments are written proofs.
