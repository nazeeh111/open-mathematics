# A connected graph that forces one rational five-direction palette

Write S = {∞,0,1,2,3}, where ∞ denotes the vertical direction. There is a connected simple graph P on twelve vertices, with two degree-three vertices and all other degrees four, for which a set of at most five directions works **if and only if** it is the image of S under an invertible linear transformation. Its two spare incidences allow P to serve as a subgraph of a larger connected graph.

Consequently the following are equivalent.

1. Every connected graph of maximum degree at most four having a vertex of degree below four has slope number at most five.
2. Every such graph has a proper drawing using the **same five slopes S**.

In particular, finding even one such graph that fails for S would prove a connected six-slope lower bound. The reduction does not assert that such a graph exists. A saturated quartic component such as the complete graph on five vertices falls outside the equivalence.

## The two possible palettes for a punctured complete graph

Let A be the complete graph on five vertices with the edge uv removed. Its other three vertices are adjacent to everyone. Consider any proper drawing using at most five directions.

If the segment uv can be added, the completed drawing uses at most six directions. If it uses five, Jamison's five-point equality case gives an affine regular pentagon. Each direction occurs on two edges, so removing uv leaves all five. If it uses six, the [five-point classification with representative coordinates](six-directions.md) gives a square together with the point (1/2,−1/2) in the square's unit coordinates. For the puncture to use at most five directions, uv must be a singleton direction. The two singleton slopes are 3 and −3, interchanged by reflection of the point set about the vertical midline of the square. The remaining five slopes are linearly equivalent to {∞,0,1,−1,−3}, which maps to S by the linear map (x,y) ↦ (x+y,2y).

Suppose instead that uv contains another vertex. Exactly one vertex can be in its interior, because each of u,v must reach all three other vertices by an unobstructed segment. Normalize their line to the horizontal; denote the abscissae of the three collinear vertices by the set L. The two remaining vertices B,C are off that line: any additional collinear vertex would give a fully present collinear triangle. For D = B,C, its three spokes to L have reciprocal slopes
$$
F_D=\{(x_D-t)/y_D:t\in L\}.
$$
None is horizontal. The direction of BC occurs in neither fan, since a shared direction would give a collinear fully present triangle.

If BC is nonhorizontal, the two fans must coincide: horizontal and BC already use two of the five directions. The affine map t ↦ x_C + (y_C/y_B)(t−x_B) then permutes L. An increasing affine permutation of three real points fixes them all and gives B=C. A decreasing one exchanges their extremes, fixes their midpoint and has linear coefficient −1. The midpoint of BC is then the middle point of L, blocking BC. Both alternatives are impossible.

If BC is horizontal, the two reciprocal slope triples are nontrivial translates. They have at least two common elements, as their union has at most four. Two equal nonzero differences in a three-element ordered set force an arithmetic progression, and the translation is one step of that progression, up to sign. The union is therefore a four-term arithmetic progression. Interchanging coordinates makes these the ordinary slopes, and makes the original horizontal direction vertical. A shear and axis rescaling take the four finite slopes to 0,1,2,3. This gives S. In both cases A uses exactly five slopes.

The two palette classes are distinct. Cross ratios of four rational slopes are rational, including the usual limiting formula for ∞. The pentagon palette has a normalization containing ∞,0,1 and −φ, with φ=(1+√5)/2, giving an irrational cross ratio. An invertible linear change acts projectively on slopes and preserves cross ratios.

## Removing the pentagon possibility while leaving a port

Let B be the complete bipartite graph with parts {0,1,5,6} and {2,3,4}, together with the single extra edge 01. The five pentagon directions cannot draw B. Here is the finite exhaustive test. By the transitive rotational symmetry of the model pentagon, normalize the oriented segment 01 to the horizontal seed used by the [exact search](palette/search.py), applying a translation and scalar multiplication afterward. The three vertices 2,3,4 each lie at an intersection of two nonparallel lines from the seed endpoints, since each forms a triangle with the seed. For each of 5 and 6, at least two of its three spokes through 2,3,4 are nonparallel. Three collinear neighbors would place two on the same ray from that vertex. Enumerate all such pair intersections, check all remaining spoke directions, distinctness, and every nonincident vertex against the actual edge segments. There is no edge 56 to check. The [Python replay](punctured_palette.py) exhausts the possibilities. The [Lean replay](lean/PuncturedPentagon.lean) tests the normalized pentagon palette in exact quadratic arithmetic.

Join A and B by a single edge from an endpoint of A's missing edge to vertex 5 of B. The other endpoint and vertex 6 still have degree three. Any five-slope drawing restricts to A and B, so the only surviving palette class is S. Existence can be checked from the following integer coordinates. In A the missing edge joins its last two vertices. In B the vertices are in order 0 through 6.

| A | B |
|---|---|
| (0,0) | (−111,−110) |
| (0,1) | (−111,−146) |
| (−1,−1) | (−75,−38) |
| (−1,−2) | (−75,−74) |
| (−1,0) | (−75,−110) |
| | (−39,−2) |
| | (−39,−38) |

The bridge is horizontal. In fact the two remaining ports can also be joined (slope 1), giving a connected 4-regular graph of slope number exactly five with the same palette restriction. The Python replay and a [Lean kernel check](lean/RationalPuncturedJoin.lean) check all 24 edges against every nonendpoint in this stronger example.

## Passing from the pin to the equivalence

For any connected graph X in statement 1, attach one spare port of P by a new bridge to a vertex of X of degree at most three. The resulting graph is connected, has maximum degree at most four, and still has a spare port in P. By statement 1 it has a five-slope drawing. Its restriction to P forces the palette into the class of S. Inverting that linear change gives a drawing of X using S. Statement 2 immediately implies statement 1. The empty graph, if allowed, is vacuous. Under either condition, every finite union of these components also uses S: translate their drawings into pairwise disjoint boxes. Thus at threshold five, incompatibility between individually admissible palettes cannot by itself defeat the entire connected class with spare incidences while preserving statement 1.

Run `python3 punctured_palette.py` and `python3 palette/fixed_five.py --witness` from this folder. These computations and the equivalence address the threshold five. The previously proved [six-slope lower bound for arbitrary graphs](README.md) uses a saturated component; the problem of an absolute bound remains open.
