# Expanders require many incident length ratios in any bounded-slope drawing

Let d bound the maximum degree and suppose every set of at most half the vertices has at least h times its size in edges leaving it, with h>0. For any fixed d,h,s,k there is an upper bound on the order of such a graph if it has an injective straight-line placement using at most s directions and at most k distinct **ordered length ratios** between different edges incident to the same vertex. The numerical directions and ratios may vary with the graph.

In particular, a positive answer to entry 17 would require drawings of arbitrarily large 4-regular expanders with an unbounded number of distinct incident length ratios. A negative answer would follow from constructing such expanders on which s slopes force at most k(s) ratios in every admissible drawing. This is a necessary test for a proposed bounded-slope construction. The test by itself gives no unbounded family for the slope count. [Existence of bounded-degree expanders, Friedman](https://arxiv.org/abs/cs/0405020)

## Frames and changes of scale

Assume the graph has at least two vertices. For each vertex v choose the length λᵥ of any incident edge and let pᵥ be its point. In the hyperfiniteness statement below, set λᵥ=1 at an isolated vertex. Represent its position and scale by the map gᵥ(x)=pᵥ+λᵥx on the plane. The maps gᵥ are distinct because the positions are distinct. If uv is an edge of length L, set rᵤ=L/λᵤ and rᵥ=L/λᵥ. Both lie in the ratio set augmented by 1. With e the signed unit direction from u to v, one obtains
$$
 g_u^{-1}g_v(x)=r_u e+(r_u/r_v)x .
$$
Write Dᵣ for dilation by r and Tₑ for translation by e. The displayed map factors as Dᵣᵤ Tₑ Dᵣᵥ⁻¹, composing from right to left. Choose one unit representative for each direction; the other sign uses the inverse translation. Each transition is a word of length at most three using s translations and k dilations, together with inverses. Identity dilations can be omitted. If only ratios of the larger length to the smaller are counted, adjoin their reciprocals first. The following finite averaging argument is uniform in the numerical maps. It specializes the established uniform amenability principle for solvable groups to these frames, with an explicit support bound. [Kionke and Schesler, §2](https://arxiv.org/pdf/2106.08742)

## A uniform probability distribution on frames

Take an integer R≥1 and put Q=2R+1. Let Z={−R,…,R}ᵏ. Denote the candidate ratios by aᵢ and the s unit translations by bⱼ. Write A(z)=∏aᵢ^(zᵢ). Sample independently and uniformly a cursor z in Z and integer coefficients c(w,j) in {−R,…,R} for every w∈Z and translation index j. Form the random map
$$
 H(x)=\sum_{w\in Z}\sum_j c(w,j)A(w)b_j + A(z)x.
$$
Its distribution μ has support of size at most $K=Q^{k+sQ^k}$. This separates the k scale generators from the s translation generators.

Composing H on the right by a dilation Dₐᵢ increments only the ith cursor coordinate. Composing on the right by translation Tᵦⱼ increments only c(z,j). Each is an injective partial update of the finite parameter box, successful on a fraction 1−1/Q. Thus the original distribution and each right translate have common mass at least 1−1/Q, even when parameter states can represent identical maps. Their sum of absolute probability differences is at most 2/Q. Inverses have the same bound by bijectivity. By the triangle inequality and invariance of this distance under right translation, the bound is ε=6/Q for any word of length at most three.

## Counting the boundary

For each map y in the finite union of the supports below, put fᵧ(v)=Pr[H gᵥ⁻¹=y]. Then ∑ᵧ fᵧ(v)=1. For adjacent u,v the two distributions differ in sum of absolute differences by at most ε: if gᵥ=gᵤt for an edge transition t then H gᵥ⁻¹=(H t⁻¹)gᵤ⁻¹. For fixed y, at most K vertices have fᵧ(v)>0 since then gᵥ belongs to y⁻¹ supp μ.

Suppose n>2K. Every positive superlevel set of fᵧ then has at most n/2 elements. Apply edge expansion to each such set and integrate over its level. Each vertex contributes fᵧ(v), and an edge uv contributes |fᵧ(u)−fᵧ(v)|. Thus summing over y gives
$$
 hn\leq \sum_{uv\in E}\sum_y |f_y(u)-f_y(v)|
       \leq \varepsilon |E| \leq \varepsilon dn/2.
$$
Take R = max(1,ceil(3d/h)); then εd/2<h/2, a contradiction. In particular
$$
 n\le 2Q^{k+sQ^k}.
$$
Since k≤Qᵏ, this implies $k\geq\log_Q(\log_Q(n/2)/(s+1))$ for n>2. For fixed d,h and a bounded number of slopes, the number of different ordered ratios at incident edges is therefore **at least of order log log n**. The argument only used distinctness of positions, so allowing crossings does not weaken it.

The same estimate tolerates exceptions. Suppose a proposed ratio list works at both ends of all but b edges, using the chosen reference lengths. Build μ from the good transitions only. On a bad edge the sum of absolute differences of two probability distributions is at most 2. If n>2K, the preceding proof gives hn ≤ εdn/2+2b. For R≥3d/h it follows that b>hn/4. Thus on a large expander a bounded list of ratio exceptions cannot be confined to a sublinear number of edges.

There is a structural consequence without a positive expansion hypothesis. Given any η>0, take R large enough that εd/2≤η. In every nonempty induced subgraph Y, apply the same weights restricted to Y. The sum of the boundaries of all their superlevel sets, integrated over levels, is at most ε times the edge count of Y. Their corresponding integrated cardinalities sum to |Y|. Some nonempty superlevel set U therefore has at most η|U| edges to Y outside U, and |U|≤K. Remove U and repeat. At most ηn edges have been cut when the graph has been partitioned into pieces of at most K vertices. This is the bounded-degree hyperfiniteness property. Both counts of drawing data are essential in this argument.

For 4-regular graphs this also bounds girth without assuming expansion. Set η=1/2 and choose R so that εd/2≤η for d=4. If girth were greater than K, each of the pieces just obtained would induce a forest. The retained graph would then have fewer than n edges, whereas removing at most n/2 edges from a graph with 2n edges leaves at least 3n/2. Hence girth ≤K for fixed s and k. In particular, bounded-slope drawings of quartic graphs of girth tending to infinity must also use arbitrarily many distinct incident length ratios.

## Quartic expanders that actually admit five fixed slopes

Let H range over a family of simple 3-regular expanders of unbounded order. Such families exist by the random regular spectral-gap theorem. Draw H with the four basic slopes using the cubic-graph theorem. Take a second copy translated a sufficiently small positive distance in a fixed fifth direction different from the four, and join corresponding vertices. This draws the Cartesian product H □ K₂. For small enough translation all vertices remain distinct and no matching segment reaches any other vertex. A shifted vertex originally nonincident to a base edge stays off its segment by positive distance. An endpoint shifted in the fifth direction moves off that edge's supporting line. The same argument works with the two copies reversed. All these 4-regular graphs therefore use one common five-direction palette. [Cubic drawing theorem](https://domotorp.web.elte.hu/cikkek/slope_new_final.pdf) · [Existence of cubic expanders](https://arxiv.org/abs/cs/0405020)

Expansion persists. If the base graph has n vertices, let a≥b be the two slice sizes of a subset of the product with a+b≤n. If a≤n/2 the two slices already give at least h(a+b) boundary edges. Otherwise they give at least h(n−a+b), and at least a−b matching edges cross the cut. This totals at least min(h,1)n ≥ min(h,1)(a+b). Thus positive expansion and degree exactly four together are insufficient to force many slopes. The incident-ratio lower bound applies to every bounded-slope drawing of these concrete graphs.

A [four-slope cover theorem](four-slope-covers.md) strengthens this example: expansion and logarithmic girth coexist with any four prescribed directions, even for covers of an arbitrary fixed connected quartic graph.

## Limits of a local rigidity approach

One way to try to force finitely many length ratios is to cover the graph by patches of bounded size rigid with prescribed edge directions. Suppose each patch's homogeneous linear equations determine its vertex coordinates up to the two translations and one common dilation. Suppose the patches can be ordered so each new patch shares at least two distinct vertices with the preceding union. Two homotheties which agree at two distinct points have the same scale and translation, including the zero-scale solution of the linear equations. Thus each prefix union is rigid. If its vertex count is u≥2, its internal edges provide rank 2u−3, so it has at least 2u−3 edges. Maximum degree four leaves at most six incidences going out of the prefix. For patches of size at most B the intervening cuts in a vertex-by-vertex order have at most 6+4B crossing edges. Large graphs built this way cannot have fixed positive edge expansion.

In particular, suppose every pair of incident edges has a bounded-size rigid patch containing both. Select one patch for each pair. Pairs can be reached from one another by successive pairs sharing an edge, by connectedness of the line graph. Their patches therefore form a connected family under overlaps of at least the two endpoints of an edge. The preceding cut bound applies even if the selected patches depend on the drawing.

Overlaps in a single vertex do allow independent scales. For example the triangles of the line graph of a cubic graph share one vertex per original edge. A fixed palette gives only finitely many shapes up to scale for each triangle, but agreement at a shared point alone does not bound the ratio of the two scales. A proof transferring the expander obstruction to slope number must supply some additional relation or a different mechanism.

The exact small-box replay in `frame_average.py` checks the side of composition, coefficient update, boundary loss, and the effect of parameter collisions. The proof gives the stated bound for arbitrary real parameters and graph sizes.

The rigid-patch cut argument assumes rigidity of every vertex in each patch. A [chain with rigid terminals and flexible interiors](rigid-terminals.md) shows that terminal rigidity alone permits unboundedly many unused incidences, even in a proper degree-four drawing.
