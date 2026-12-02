# A bipartite 4-regular graph of slope number exactly five

Let H be the disjoint union of the complete bipartite graph K₄,₄ and the five-crown C, the graph K₅,₅ with a perfect matching removed. These are connected bipartite 4-regular graphs and each has slope number four. Their **eighteen-vertex union has ordinary slope number five**. This includes drawings with crossings and with collinear vertices wherever no edge contains a nonincident vertex.

The obstruction is incompatibility at four directions. Every four-slope drawing of K₄,₄ has directions linearly equivalent to the harmonic set {∞,0,1,−1}. No four-slope drawing of C uses that set. Five common directions suffice: in a regular decagon put the two parts at indices 2i and 1−2j modulo ten. A chord direction is determined by the sum of its endpoint indices, since the chord is perpendicular to the radial line at their mean angle. Use 0≤i,j<4 for K₄,₄. Use 0≤i,j<5 and i≠j for C. The first example uses all five odd sums and the second uses four. Translate one decagon into a disjoint box. For K₄,₄ alone the same construction with indices modulo eight uses just four slopes. No line meets a circle at three distinct points.

The balanced complete bipartite slope number sn(K_d,d)=d is known. The palette restriction and the crown test are what is needed for the union here. [Dujmović, Suderman and Wood, *Graph drawings with few slopes*](https://users.monash.edu/~davidwo/papers/DSW-Slopes-CGTA.pdf)

## Which four directions can draw K₄,₄?

Here is the argument for every d≥2. In a proper drawing of a d-regular graph using d directions, a corner of the convex hull must use every direction. Its incident edges lie in an angle less than π, and two neighbors on one ray would cause a blocker. For each direction, both parallel supporting lines therefore contain a hull side: either the support already contains a side, or its single exposed corner would have nowhere to put the incident edge of that direction. This gives at least 2d distinct hull sides. For K_d,d there are only 2d vertices, so **every vertex is a corner**, even though the drawing was unrestricted at the outset.

More generally let p₀,…,p_{N−1} be all the vertices of a strictly convex drawing of a connected d-regular graph using d directions, in cyclic order. Each direction pairs the vertices in a perfect matching. For a given normal, each of the two supporting levels is a side; the projection values along the two chains between the supporting sides are strictly monotone. A matching pairs the two vertices at the same projection level, in reverse cyclic order. Thus, on indices modulo N, the pairing takes j to s−j for some s. It has no fixed point, so N=2m and s is odd. Different directions give different pairings.

These are precisely the connected cyclic Haar graphs: on two copies of Z/m, join i on the left to j on the right when i−j belongs to a fixed d-element set. Indeed, label polygon indices by 2i on the left and 1−2j on the right. Their sum is 1+2(i−j), so each odd s selects one difference. Conversely those very indices on a regular 2m-gon draw the graph with d slopes. In particular every such connected quartic graph has **ordinary** slope number four.

The slopes in the original convex drawing can also be recovered up to a *single* linear transformation. Let θ=2π/N and form the two-dimensional complex vector Z=Σⱼ pⱼ exp(ijθ). Its real and imaginary parts are linearly independent. To prove this, take any nonzero real normal n and put yⱼ=n·pⱼ. The positive and negative increments yⱼ₊₁−yⱼ lie on disjoint cyclic arcs of indices, since projection increases and then decreases around a convex polygon. Both signs occur. On the regular N-gon of index points, a chord through the gaps strictly separates their two supports. The normalized positive and negative weighted means cannot coincide. Hence Σⱼ(yⱼ₊₁−yⱼ)exp(ijθ)≠0. This equals (exp(−iθ)−1)n·Z.

Let A have columns Re Z and Im Z. For the normal n of pairing s, yⱼ=y_{s−j}, so w=n·Z satisfies w=exp(isθ) conjugate(w). Therefore Aᵀn has angle sπ/N modulo π. Applying A⁻¹ to the placement gives precisely the corresponding regular-polygon chord directions. In K_d,d all d odd values of s occur modulo 2d, so the palette is linearly equivalent to d equally spaced directions. For d=4 this is the harmonic palette. This reasoning is related to U-polygons in discrete tomography, where each vertex is paired along every prescribed direction. [Gardner and Gritzmann, Proposition 4.2](https://doi.org/10.1090/S0002-9947-97-01741-8)

## Excluding harmonic directions for the crown

Write red vertices as 0,…,4 and blue vertices as 5,…,9, omitting pairs i,i+5. The hull argument gives at least eight corners. Swap colors if needed and choose four red corners; at most two blue vertices can be noncorners. Among the six segments spanned by the four chosen corners, at least one has no common blue neighbor in its interior. Each noncorner blue vertex lies on at most two of their segments, since segments with a shared endpoint meet nowhere else. Hull corners cannot lie in these interiors. A common neighbor collinear with a chosen pair cannot be outside the segment either, since the nearer endpoint would block its edge to the farther one. Relabel that pair 0,1 and the other two chosen corners 2,3, permuting the blue labels along with the reds.

Using translation, coordinate reflections, coordinate exchange and a uniform change of scale, normalize the two selected vertices to (0,0),(1,t) with 0≤t≤1. All these transformations preserve the harmonic directions. The [standalone exact enumeration](palette/harmonic_crown.py) then places vertices in order
`0,1,7,8,9,2,3,5,6,4`. Each of 7,8,9 uses nonparallel lines to 0 and 1 by the choice of the pair. Each of 2,3 has two earlier neighbors on distinct lines since it is a hull corner. Each remaining vertex has three earlier neighbors, at least two on nonparallel lines in every proper drawing. Enumerating intersections from the eligible pairs therefore covers every placement, including those with noncorners. At each corner all its incident directions must be distinct.

For the open-interval search all candidate coordinates are affine in t because the four directions are fixed. If an edge direction is possible only at isolated roots, record those roots for a separate search. Identically collinear blockers partition surviving intervals at roots of affine coordinate-order comparisons. Ignoring accidental blockers on isolated parameters in the generic search only enlarges the set being tested. A direction already known identically for two distinct symbolic points cannot change to another at an isolated parameter without the endpoints coinciding. The eight intersection steps require at most eight divisions by two, so the replay can work with integer coefficients after initial scaling by 256.

No open branch survives. All 20 exceptional parameters, including 0 and 1, fail on re-enumeration with exact coordinates. This checks every actual edge against every third vertex. An independent [SMT-LIB generator](palette/crown_smt.py) uses the full set of real coordinate variables with only the first edge normalized. It encodes the four directions by equality of normal projections. For any two distinct points on such a line, h(x,y)=x+7y strictly orders that line; every other point on the line must lie outside the interval of endpoint values. Z3 returns `unsat`.

## Replay and scope

```sh
python3 palette/harmonic_crown.py
python3 palette/crown_smt.py | z3 -in
```

The first command uses only the Python standard library. The [Lean certificate](lean/CyclicDirections.lean) checks the cyclic indexing, the finite polygon direction counts, and the normalized horizontal seed case t=0 of the exclusion. The Fourier argument and the remaining parameter cases are outside that Lean certificate.

This example shows that even bipartite quartic components can require more directions together than separately. The earlier [six-slope lower bound for the full class](README.md) still stands. Neither example determines whether there is an absolute upper bound.
