# Spanning trails in linear-size placing tetrahedralizations

[Article](../placing-trails.pdf) · [LaTeX source](../placing-trails.tex) · [Source archive](../placing-trails-arxiv.tar.gz)

A placing order starts with a tetrahedron and inserts the remaining sites one at a time. Each insertion cones the new site to the visible facets of the earlier hull. It keeps all earlier cells.

For a convex three-polytope with no four vertices coplanar, one order gives a collapsible dual at every full-dimensional prefix. A second construction for $n\ge7$ gives a two-connected collapsible dual at every prefix from seven vertices onwards. Both completed meshes have at most $1+8(n-4)$ cells, improving to $8n-52$ for $n\ge11$. The joint construction sometimes adds more than eight cells at an individual step. A group of smaller insertions pays for that step.

A collapsible graph has a connected spanning subgraph with any prescribed even set of odd-degree nodes. With the empty set, the resulting closed trail visits every tetrahedron once or twice and each tetrahedron with a boundary face once. The argument allows repeated cells and leaves [TOPP 29](https://topp.openproblem.net/p29) open.

## Exact checks

From this folder run the three commands with Python 3.10 or later, using the standard library and enabled assertions.

```sh
python3 -B connected.py
python3 -B core34.py
python3 -B independent.py
```

The [constructive program](connected.py) computes orders by deletion. It checks all orientation signs, the counting identities and inequalities of Section 4, the meshes made by forward placing, and the graph contractions. For the joint construction it also tests cut vertices at each relevant prefix. By default it compares the resulting coordinates and orders against [orders.txt](orders.txt). To test more examples, pass paths to JSON files with an integer `vertices` array of triples, at least seven sites in convex position and no four coplanar.

The 58-point moment curve tests three groups of small deletions before large ones. The pairs of large degree and number of small deletions are $(57,27)$, $(29,13)$ and $(15,6)$. The 12- and 13-site moment curves reach the cap on the independent set at degrees eleven and twelve without shortening it. Two perpendicular chains give four high sites of degree eleven. A suspension with eleven rim sites gives two proposals for the same high diagonal. This test shortens a set of five to four.

The [34-site checker](core34.py) tests the example of Section 5. The graph remains connected after each triple of sites is removed. The reverse search uses a current set of sites and an optional required terminal facet. It finds no chronological placing path in 313 states. A [two-ended witness](interval34-witness.txt) gives a placing order and an 88-cell traversal. Every earlier mesh occurs in a single interval. A separate 52-cell traversal uses a pulling mesh. The search and the two positive checks use the same integer coordinates.

The [independent reader](independent.py) does not import either program. It consumes the stored [coordinates and orders](orders.txt) for the fourteen constructive tests. Each line is a JSON object with one coordinate list and two permutations. Each orientation is computed once per quadruple and entered for its four faces. The reader reconstructs the entire boundary directly from the supporting triples at each prefix. For 420 prefixes across the 28 orders it tests the boundary, the sides of shared triangles, and exact equality with the hull volume. For the relevant prefixes it separately contracts parallel pairs and triangles, and checks two-connectivity by deleting each dual node in turn. On the six-site octahedral type it enumerates all 30 possibilities for the last two sites. Two additional tests place a point over either three or four octahedron facets. They try all two and six oriented triples of successive bases respectively, then check every even set of odd-degree nodes by direct enumeration of connected spanning edge sets.

For the four-connected example the independent reader constructs the coordinates from Section 5. At each reverse step it computes the entire smaller hull and enumerates simple paths through the new cells. It obtains the same 313 rejected states. It also checks the interval witness at all 31 full-dimensional prefixes.

| Input | Sites | Cells in part (1) | Cells in part (2) |
|---|---:|---:|---:|
| Octahedral type plus one stacking | 7 | 7 | 7 |
| Icosahedral type | 12 | 18 | 24 |
| Two perpendicular chains | 20 | 33 | 63 |
| Moment curve | 32 | 57 | 85 |
| Moment curve | 58 | 109 | 162 |
| Suspension with a 30-site rim | 32 | 57 | 84 |

The proofs in Sections 2–4 apply to arbitrary sizes. Section 5 uses its finite calculation as part of the proof.
