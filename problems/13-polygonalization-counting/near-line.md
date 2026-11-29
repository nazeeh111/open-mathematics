# Exact counting parameterized by the number of points off a line

**Theorem.** Let $P$ be a set of distinct binary-rational planar points, of total input bit length $L$. Let $k$ be the minimum number of points one can delete to leave a collinear set. The number of undirected simple straight-line polygonalizations of $P$ can be computed in $2^{O(k\log(k+2))} L^{O(1)}$ bit operations. A polygon may have straight angles. Each supplied point is a vertex, and the closed polygonal curve must be simple. We count cyclic shifts and reversals once.

[Eppstein, Algorithmica (2024), concluding remarks](https://doi.org/10.1007/s00453-024-01255-y) asks about fixed-parameter time for counting or per-output listing, with either distance to collinearity or number of interior points as parameter. This theorem concerns counting with distance to collinearity. The [traceback argument](near-hull.md#listing-consequence-for-either-parameter) also gives a per-output bound. The general-position instances of [TOPP 16](https://topp.openproblem.net/p16) can have $k=n-2$, so this parameter bound leaves the unrestricted complexity question open.

## What the algorithm enumerates

Return zero for fewer than three points or a wholly collinear set. Test all lines spanned by pairs of points and take one containing the most points. Write its points as $u_1,\ldots,u_m$ in order of increasing projection onto the line, and write $K$ for the remaining $k$ points.

An edge with both ends on the line can only join consecutive input points there. Otherwise it passes through a third polygon vertex. The subgraph of the polygon induced by the line vertices is therefore a collection of disjoint runs, each covering an interval of consecutive points in monotone order. These intervals partition the line list. Singletons count as runs. There are at most $k$ runs: each has two incidences with off-line vertices, and those vertices have total degree $2k$.

For every pair of points of $K$, intersect its spanned line with the input line, recording a cut if the intersection exists. Split the input line into the open intervals between successive cuts and the individual cut points. This gives at most $2\binom{k}{2}+1$ cells, including unbounded intervals. Several cuts may coincide.

Enumerate the following data:

1. The number of runs, between one and $\min(k,m)$, and whether each run in line order is a singleton or has two distinct ends.
2. A nondecreasing cell sequence for the resulting ordered endpoint slots (one slot per singleton and two per longer run).

For each choice count its embeddings into the list $u_1,\ldots,u_m$. The first and last slots must be placed at indices $1$ and $m$. A slot strictly follows its predecessor and must match its chosen cell. Across a run boundary it must immediately follow its predecessor. These conditions are sufficient: they specify precisely the disjoint runs covering all $m$ points. For a single slot they require $m=1$.

For example, let $d_j(i)$ count embeddings of the first $j$ slots ending at $u_i$. Initialize the first slot at index one if it matches. For matching later slots use $d_{j-1}(i-1)$ across a boundary and $\sum_{a<i}d_{j-1}(a)$ within a long run. All other entries are zero. Read the final value at index $m$. Prefix sums and a predecessor for each positive entry give the count and one representative embedding in $O(km)$ arithmetic operations. Skip choices having zero multiplicity.

## Why one representative suffices

Retain $K$ and the representative endpoints. In the complete geometric graph on these at most $3k$ points, enumerate undirected Hamiltonian cycles. Require the edge between the two ends of each long run, forbid every other edge with both ends on the line, and test simplicity with exact closed-segment predicates, including overlaps of incident edges. Let $b$ be the resulting number.

For any two embeddings of the same slots, corresponding triples have the same orientation sign. With two line points this follows from their order and the fixed side of the off-line point. With one line point and two off-line points it follows from the cell construction, including equality on a cut. With three points all on or all off the line it is immediate. For collinear triples their betweenness is fixed as well: line triples retain their order, off-line triples are fixed, and collinearity with two off-line points pins the remaining point to the unique intersection with their line. Thus every segment-intersection test is invariant, as are incidence, overlap and the prescribed and forbidden edge tests. Every embedding gives the same $b$.

Contracting each long run of an original polygon to its segment merely suppresses internal straight-angle vertices. Its geometric trace is unchanged and yields one of the counted skeleton cycles. In the other direction, subdivide each required segment at all line points between its ends. This recovers a simple spanning polygon with exactly the prescribed runs. Disjoint runs with adjacent intervals remain distinct because any additional edge joining their endpoints was forbidden. The original point set is noncollinear, so the contracted cycle has at least three vertices: with one off-line point, there is a single run covering at least two line points. These operations are inverses on undirected cycles. Each original polygon determines its unique ordered runs and slot cells. Summing $b$ times the embedding multiplicity therefore counts every polygon exactly once.

## Complexity and verification scope

There are at most $k2^k$ run-type choices and $O((1+k^2)^{2k})$ cell sequences per choice. Fewer than $(3k)!$ permutations suffice per representative when rooted at a fixed label. Line selection, sorting, classifying cells, scanning multiplicities and each cycle test have polynomial bit cost in $L$ and $k$. Determinants and intersections use constantly many operations on input rationals. Embedding counts are at most $m^{2k}$, and counts of cycles have $O(n\log n)$ bits. These bounds give the stated fixed-parameter running time. In particular the scan over long collinear runs contributes a polynomial of fixed degree in the input length.

The proof is combinatorial. Lean checks the placement recurrence and orientation normalization. The geometric run decomposition and complexity bound have written proofs.
