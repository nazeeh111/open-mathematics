# An exact parameter test for the six-slope question

Put φ=(1+√5)/2, K=Q(φ), and use the pentagon chart P={∞,0,−1,−φ,−1/φ}. Write R={∞,0,1,−1,3,−3}. Directions are points of the real projective line. The [five-point classification](six-directions.md) leaves just R and the one-parameter family P∪{t} when a common six-slope palette must draw the complete graph on five vertices.

**Six slopes suffice for all finite graphs of maximum degree four if and only if at least one of the following holds.**

- One real palette R or P∪{t} draws every graph.
- There is a real algebraic direction α and one side of α such that, for each graph G, **every** t sufficiently close to α on that side gives a drawing of G in P∪{t}. How close is sufficient can depend on G. At infinity take a local reciprocal coordinate.

This criterion retains the distinction between a palette for each finite graph and one real palette for all graphs. There is no decision here that either alternative holds.

## How to find the parameter intervals for one graph

Translate vertex 0 to the origin. For each unordered pair of the n vertices, form rows giving its x- and y-coordinate differences and the linear forms Δy−sΔx for all finite s in P∪{t}. The vertical direction is tested by Δx. The resulting matrix A(t) has d=2(n−1) columns and full column rank for all real t, since differences from vertex 0 give a coordinate basis. Handle n≤1 directly.

The signs of all these forms on one placement determine distinctness, allowed directions and absence of a blocker. For example, if a third vertex lies on the supporting line of an edge, use its x-order relative to both endpoints, or its y-order for a vertical edge. This permits nonincident vertices on the line outside the segment.

The signs of the d-row minors determine which row-sign patterns placements can realize. To see this, fix a realizable nonzero pattern and take the closed cone obtained by replacing its strict inequalities by weak ones, retaining its zero equations. The cone lies in a closed coordinate orthant because coordinate rows occur. Intersect it with the hyperplane on which the sum of the absolute coordinate values is one; within the orthant that sum is linear. The slice is a bounded polytope. Each vertex lies on a ray determined by d−1 independent active rows. Otherwise a nonzero motion preserving all active equations and the slice would disprove extremality. A vector on that ray is the signed cofactor vector of those rows, up to sign and positive scale. Its pairings with *all* rows are d-row minors, with the appropriate row ordering.

The original placement after normalization is a convex combination of slice vertices. For each required strict sign, some ray in this combination gives the strict sign there. If the full-minor signs are preserved, the same cofactor constructions give nonzero rays with the same signs; adding them gives the desired pattern. Reverse the parameter choices for the converse. The zero placement needs no such argument.

The nonzero minors are polynomials over K of degree at most n−1 since only the n−1 x-columns depend on t. Isolate all their real roots. Test the roots and one sample per complementary interval, and test the vertical direction separately. At a sample the above ray test, or exact linear feasibility for finitely many patterns, decides the drawing question. This is a finite procedure, with no efficiency claim. The same minors work for all graphs on the given n vertices. In particular the feasible set U(G) is a finite union of intervals and points with algebraic endpoints.

## A sharper bound on algebraic boundary degrees

Every finite boundary outside P has degree over K at most **floor(3(n−1)/4)**. Consider any nonzero d-row minor vanishing at that boundary. Regard its rows as edges on the n vertex indices with their assigned direction labels; repeated pairs are permitted. The t-edges form a forest, since a cycle in one direction makes the corresponding rows dependent. Write c for its number of components, including isolated vertices. There are n−c variable rows, so the minor has degree at most n−c.

The fixed-row graph F is connected. Otherwise moving every vertex of one component not containing vertex 0 by the same vector (1,t) gives a nonzero kernel vector for every t. On the variable forest write yᵢ=t xᵢ+zᵢ, with z constant on each forest component and zero on the component of 0. Each fixed finite edge of slope s prescribes
$$
x_i-x_j=-(z_i-z_j)/(t-s).
$$
A vertical edge prescribes xᵢ−xⱼ=0. Integrate these differences along a spanning tree of F starting at x₀=0. The remaining |E(F)|−n+1=c−1 edges impose precisely c−1 cycle equations on the c−1 unknown z values. Away from P this square system is singular exactly when the original minor vanishes. Multiplying each cycle equation by the product of t−s over the four finite base slopes gives polynomial entries of degree at most three. Its determinant is not identically zero, since the original minor is not. The degree of any such root over K is therefore at most min(n−c,3(c−1)), which is at most floor(3(n−1)/4). If c=1 the reduced system is empty and has no roots off P.

[Exact determinant replay](palette/direction_minors.py) gives a four-vertex assignment with determinant φ−t and a proper rectangle at its isolated root. A second minor has degree three but all its roots are at a base slope. The [transfer construction](palette-transfer.md) gives n=6(m+1) and an isolated parameter of degree m over K for each power of two m. At least one full minor must vanish there without being identically zero: otherwise the labeled sign test would remain feasible on a neighborhood. Thus even for maximum degree four a bounded-degree list of algebraic numbers cannot sample every feasible labeled instance. The ordinary graphs in this lower-bound example have a common rational redraw for even m.

## Why only one-sided algebraic limits remain

Suppose every graph admits at most six slopes. If R is not universal, fix a graph that fails for R. Enumerate all finite graphs of maximum degree four. For each initial segment include that fixed graph and the complete graph on five vertices in a disjoint union. Draw the union, normalize the palette using its complete component, and obtain a common parameter t for the initial segment. A five-direction pentagon palette can be extended to six if needed. Thus all finite intersections of the U(G) are nonempty.

Choose one parameter per prefix. The real projective line is compact, so a subsequence converges to some α. A constant subsequence gives a real common parameter. Otherwise pass to a subsequence approaching from one side. Every U(G) then contains an entire punctured interval on that side because it has only finitely many boundary points. If α is transcendental, none of the sets has a boundary there, so α itself works for every G. This leaves only the stated one-sided alternatives at algebraic α. Conversely, the interval condition gives a suitable real t for every finite input, including disconnected ones. A repeated direction at α poses no problem, as the interval uses neighboring parameters.

## What extends to arbitrary palette sizes

For connected graphs with at least one spare incidence, any finite list of them can be embedded together in one connected maximum-degree-four graph still having a spare incidence. Join one spare port of each to its own vertex of a new path. The path vertices have degree at most three after attachment. Thus for any k, a graph-dependent k-bound for this class is equivalent to one common k-palette for every finite list, and by the [ordered-field argument](routes.md) to one palette over an ordered field for the entire class. The five-palette pin gives an actual [real rational palette at k=5](five-palette-pin.md). For the full class the analogous finite-list step uses disjoint unions. A saturated quartic component cannot be attached by this path argument.

After normalizing three distinct directions to 0,1,∞, the same row-sign proof works for k−3 real palette parameters. The total degree of every full minor is still at most n−1. This gives finite tests for any fixed k and n. Neither the six-direction criterion nor these finite tests decide boundedness as n and k vary.
