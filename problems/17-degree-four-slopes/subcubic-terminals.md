# How many terminals can a subcubic frame lock?

Let a finite simple graph H have a proper straight-line drawing p. Crossings are allowed. Fix the direction of each edge to the one in p, and designate a vertex set T as terminals. Assume every vertex outside T has degree at most three. Let W be the real vector space of placements satisfying all the edge parallelism equations. Write W|T for its projection onto the terminal coordinates. Then

$$
\dim(W|T)\ \ge\ 2|T|-|E(H[T])|-\lfloor |\delta(T)|/2\rfloor
=\left\lceil\tfrac12\sum_{v\in T}(4-\deg_H v)\right\rceil .
$$

Here δ(T) consists of the edges with exactly one endpoint in T. In particular, in a subcubic frame, seven or more terminals cannot have their positions fixed up to translation and a common scale. This applies even when internal vertices are free to move. More precisely, if all terminals move by a common homothety and translation, their total number of unused incidences relative to degree four is at most six.

## Proof

Orient the edges. For each edge e choose a nonzero normal nₑ to its direction. Its equation on the two endpoint coordinates has entries +nₑ and −nₑ. Let A denote the matrix of these rows, so W = ker A. A linear relation on terminal coordinates holds throughout W precisely when extending it by zeros in all interior columns gives a row combination of A. Equivalently, attach a scalar stress to each edge and require the signed vector sum of stress times normal to vanish at each interior vertex. The attainable loads on T form the annihilator of W|T. It suffices to bound the dimension of this load space.

At each interior vertex of degree three, the three edges cannot all be parallel. Two neighbors on the same ray would put the nearer one inside the segment to the farther one. Thus the local normal matrix has rank two and its kernel has dimension one. At degree at most two the kernel has dimension at most one as well, since every edge normal is nonzero. At each interior vertex with a one-dimensional kernel, fix a generator. Every local equilibrium is a scalar multiple of it. Call an incidence active if its generator coordinate is nonzero. Vertices with trivial kernel have no active incidences.

Connect two interior vertices for propagation when their common edge is active at both ends. In each resulting component all vertex multipliers are determined by a single scalar, since the two endpoint representations must agree on the shared edge stress. Cycles or edges active at only one end may force this scalar to zero. Any edge between distinct propagation components has zero stress. Accordingly each component contributes at most one dimension to the load at T.

A component giving nonzero load at T must use at least two edges of δ(T). Indeed, sum equilibrium over the component. Internal forces cancel, and a single nonzero boundary vector cannot sum to zero. Distinct components use disjoint crossing edges. The loads from all interior components thus have dimension at most floor(|δ(T)|/2). Edges internal to T contribute at most one further dimension each. Subtracting these bounds from 2|T| proves the inequality.

Proper placements form a relatively open neighborhood of p in W. Distinct points and nonincident vertex–segment pairs have positive clearance in this finite drawing. Hence any extra terminal dimension gives an actual proper motion, by taking a sufficiently small step from p. Translations and common scale span at most three terminal dimensions. This proves the six-incidence consequence.

## Sharpness and scope

Take two triangles on the parabola points (x,x²), with x = 0,1,2 for the first and 3,4,6 for the second. Join corresponding vertices. This triangular prism is simple, cubic and properly drawn because a line meets the parabola in at most two points. Each triangle with prescribed directions can only translate and scale. Subtract a single translation and common scaling placement agreeing with the first triangle. The residual motion on the second triangle has the form t + s p. For s ≠ 0 the three joining lines would all pass through −t/s. The lines have equations y=3x, y=5x−4, and y=8x−12. The first two meet at (2,6), off the third. For s=0, t must be parallel to all three lines, hence zero. All six terminals are therefore locked jointly, and six unused incidences are attained.

The bound concerns a subcubic frame with prescribed edge directions. It limits one strategy for forcing many slopes upon adding a matching. The dimension calculation does not imply that the matching can be drawn with any bounded number of directions. The earlier [quartic construction](rigid-terminals.md) has degree-four interior vertices.

[Lean 4 certificate for the sharp example](lean/TriangularPrism.lean) checks the prism, its six parabola points, and the equivalence between preserving its nine prescribed directions and applying a single translation and scale. The general terminal-dimension inequality is proved above.
