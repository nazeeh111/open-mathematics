# Exactly which six-direction palettes survive the twelve-vertex test?

**Result.** A set of six distinct directions draws the twelve-vertex graph from [the main proof](README.md) if and only if it draws its complete component. Up to an invertible linear change of coordinates, the possibilities are

1. the five pentagon directions with any distinct sixth direction, or
2. the set R = {∞,0,1,−1,3,−3}.

Thus the seven-vertex component detects the failure at five directions and imposes no further restriction at six. Any argument excluding six for the whole degree-four class must supply another graph or family. The classification concerns one palette at a time, and applies to a drawing of a disjoint union since components can be translated apart.

## Five points using exactly six directions

A proper drawing of the complete graph on five vertices has no collinear triple. A direction class contains at most two edges. If six directions occur on ten edges, precisely four classes consist of two parallel edges apiece. Each such pair covers four vertices and omits one.

First suppose two pairs omit the same vertex E. The remaining four vertices form a parallelogram: the two disjoint perfect matchings on them are the two pairs of opposite sides in their alternating four-cycle. Normalize them to the corners of the unit square. Its other two edges are diagonals of different slopes. Thus each of the remaining two repeated directions involves an edge from E parallel to a square edge. An edge from E to a corner cannot follow a horizontal or vertical line, nor the diagonal through that corner, because those lines already contain another square vertex. It must follow the other diagonal direction. The four available lines are x+y = 0 or 2, and y−x = −1 or 1. Two of these must meet at E. The four intersections are equivalent under symmetries of the square. For the representative E=(1/2,−1/2), reading off all ten edges gives exactly R.

Otherwise four different vertices are omitted. The fifth, V, occurs in each comparison. Set V at the origin. Each comparison pairs a different radial edge to Pᵢ with an edge among the other three outer vertices. Let σ(i) be the outer vertex omitted in that comparison. This is a fixed-point-free permutation of the four indices. A 2-cycle would reuse the same complementary outer edge in two pairs; thus σ is a 4-cycle. Relabel so σ(i)=i+1 modulo four. We have Pᵢ parallel to Pᵢ₊₂−Pᵢ₊₃. Choose P₀=(1,0), P₁=(0,1) by a linear change, possible since V,P₀,P₁ are noncollinear. The first three constraints give P₂=(−b,b) and P₃=(1,b). The fourth gives 1−b−b²=0. Now the two unused edges have vectors P₀−P₂=(1+b,−b) and P₁−P₃=(−1,1−b); their determinant equals 1−b−b². They too are parallel, contrary to the count of exactly four paired classes. This exhausts the cases.

If the complete graph uses only five of the available six directions, Jamison's equality theorem gives the pentagon case. Six distinct directions cannot support this graph with fewer than five used. For related classifications Pilatte's published n+1 theorem is stated for n ≥ 7; the five-point calculation above is self-contained. [Jamison](https://doi.org/10.1016/0012-365X(86)90012-9) · [Pilatte](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v27i1p24/pdf/)

## Drawing the seven-vertex component in all these palettes

In R, give vertices 0 through 6 the respective coordinates

    (0,0), (0,6), (−6,0), (−6,6), (−1,3), (−3,−3), (−3,9).

The exact rational [verifier](palette/rational_six.py) checks all prescribed edges and third vertices. Its restricted search through 18 vertices also accepts every enumerated regular completion. That search uses the two-neighbor ordering from the [tree-partition result](tree-partitions.md).

In the pentagon chart let f = (1+√5)/2. The five base slopes are ∞,0,−f,−1,−1/f. For an extra positive slope t use

| Vertex | x | y |
| ---: | ---: | ---: |
| 0 | 0 | 0 |
| 1 | 1 | t |
| 2 | 1 | 0 |
| 3 | 0 | t+f |
| 4 | −f(t+1) | f²(t+1) |
| 5 | −ft | f²t+f |
| 6 | −f(t+1) | t+f |

The two matching edges have slope t. The [symbolic verifier](palette/pentagon_extension.py) expands all the edge-direction determinants using f²=f+1. For distinctness it finds a coordinate difference with all nonzero coefficients of one sign. For each edge and third point it finds either a nonvanishing determinant by the same sign test, or a positive dot product of the vectors from the third point to the endpoints. The latter excludes segment membership even when the points are collinear. These are polynomial certificates valid for **every** t>0.

The powers of the linear map T(x,y)=(−y,x+fy) permute the five pentagon directions cyclically and transitively permute the five gaps between them on the real projective line. Positive finite slopes are exactly the gap between 0 and ∞ in this chart. Therefore any extra direction can be brought into this gap and the drawing pulled back. The complete component can use its original five directions throughout.

## The remaining parameter is one-dimensional

For each finite degree-four graph G let U(G) be the set of finite real t for which G draws with the pentagon palette augmented by slope t (repetitions harmless). For a universal upper bound of six, test disjoint unions with the complete graph. If R works for every graph, six suffices. Otherwise fix a graph failing R. Six suffices exactly if the sets U(G) have the finite intersection property: a common parameter draws each finite list of graphs, and translating the separate drawings apart draws their union. To see necessity, include the graph failing R and the complete graph with the finite list before classifying the six directions. An affine change normalizes the pentagon. If the supplied palette has fewer than six directions, adjoin arbitrary unused directions first.

For a graph on n ≥ 2 vertices, U(G) is a finite union of intervals and points. Every finite boundary point is algebraic of degree at most n−1 over the field of the pentagon coordinates. Here is a way to obtain that bound without eliminating quadratic segment tests. Pin one vertex to the origin. For every distinct pair include the linear form measuring the signed offset in each palette direction, using Δx for vertical and Δy−sΔx for finite slope s. The signs of these forms give distinctness, all edge-direction tests and whether any collinear third point lies between the endpoints (use the x-order for nonvertical edges and the y-order for vertical ones). The horizontal and vertical directions are both present.

Fix a full sign assignment compatible with the graph. Replace zeros by equalities and all other signed forms by inequalities with right side 1. Feasibility is equivalent by positive rescaling of a finite system of strict inequalities. All rows together span the 2(n−1) variable coordinates since x- and y-differences with the origin occur. Any nonempty such polyhedron has a point with a full independent set of tight rows. Indeed, if the tight rows have deficient rank, move in their kernel in a direction changing some other row. Choose its sign to decrease some slack. Stop at the first newly tight inequality and repeat. The newly tight row increases the rank.

Enumerate the full-rank choices and use Cramer's rule. Feasibility is decided by signs of their determinants and of augmented determinants obtained by testing the candidate against each remaining row, with the right-side column adjoined. The variable t only occurs in the n−1 x-coordinate columns. Each determinant polynomial thus has degree at most n−1 over the field of the five base slopes. Discard identically zero polynomials. Signs are constant between successive real roots across this finite list. Taking the union over the finitely many sign assignments proves the assertion. A fixed finite instance could therefore be tested with rational interval samples and algebraic endpoint tests. This argument bounds the degrees of possible endpoints; it supplies no uniform bound on the order of graphs needed to test a palette.

The finite intersection property need not select one real t. For clarity, enumerate all finite graphs in the class and draw larger and larger initial lists. The choices of t have a convergent subsequence on the real projective line. Split further according to whether they equal the limit or approach it from a fixed side (at infinity use either unbounded tail). Each initial graph is feasible on that subsequence eventually. Because its feasible set is semialgebraic in one variable, either the limit itself works for every graph, or each graph works on some one-sided interval up to that same limit. At a finite transcendental limit the boundary-degree result forces the limit itself to work. Any exceptional finite limit would therefore be algebraic. No implication here establishes existence of any of these universal cases.
