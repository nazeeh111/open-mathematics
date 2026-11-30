# Hardness routes for counting polygonalizations

Let $N(S)$ be the number of unoriented simple spanning polygons of a finite set $S$ of distinct rational points in general position. [TOPP Problem 16](https://topp.openproblem.net/p16) asks for the complexity of computing $N(S)$.

## A parsimonious obstruction

The function belongs to #P. Label the input points $0,\ldots,n-1$, guess a vertex sequence beginning with $0$, and require its second label to be smaller than its last. The canonicalization leaves one accepting witness per unoriented polygon. Test simplicity with exact orientation determinants on all disjoint pairs of edges.

The positivity problem is polynomial time. For $n\ge 3$, take a hull vertex $v$, and connect the other vertices in increasing angular order about $v$, closing both ends at $v$. All rays are distinct in general position, and the rays lie in a wedge of angle less than $180^\circ$. Each edge of the resulting path lies in the wedge between its two consecutive rays. The disjoint wedge interiors rule out crossings.

Thus a parsimonious reduction from #SAT to instances of size at least three in general position is impossible, because an unsatisfiable formula has count zero. If trivial zero instances with fewer than three points are admitted, such a reduction would decide SAT in polynomial time. This leaves reductions that can remove a positive offset or combine multiple target counts.

## Extracting an edge count with two oracle calls

Assume $|S|\ge 3$. Take $a,b\in S$ and a point $q$ in the relative interior of $ab$ on no other line spanned by $S$. Take rational probes $p_+$ and $p_-$ a sufficiently small distance from $q$ in opposite directions transverse to $ab$. Write $E_+$ for the number of polygonalizations of $S\cup\{p_+\}$ that use $ab$ and in which every neighbor of $p_+$ other than $a$ and $b$ lies on its side of $ab$. Define $E_-$ likewise. Then
$$
N(S\cup\{p_+\})-N(S\cup\{p_-\})=E_+-E_-.
$$

To prove the identity, keep the vertex labels fixed during the move. Only the orientation of the triple $a,b,p$ changes sign. Any crossing status that changes must involve a disjoint pair of edges with all three of $a,b,p$ among their endpoints. At the collinear position, the pairs $ap,bx$ and $bp,ax$ are disjoint for all $x\in S\setminus\{a,b\}$. Their crossing status therefore stays fixed close to $q$. For $ab,px$, the crossing test changes exactly according to the side of $x$ relative to $p$. The intersection of $px$ with the line $ab$, when it exists, tends to $q$ and so belongs to the interior of $ab$. A cycle lacking $ab$ has identical validity on both sides. A cycle using $ab$ with probe neighbors on opposite sides is invalid on both sides. At least one neighbor lies outside the endpoint pair, since otherwise the three edges form a triangle component in a cycle of length at least four. With all nonendpoint neighbors on the same side, a cycle can only be valid when the probe is on that side, and the contributions are exactly $E_+$ and $-E_-$.

The probes can be constructed with polynomial bit length. Try more than $\binom{|S|}{2}$ equally spaced rational interior points on $ab$ to find $q$ avoiding the other lines. In a rational transverse direction each orientation determinant involving the probe is affine in the displacement parameter. Take a positive rational step below every positive absolute root for the determinants involving lines other than $ab$. Computing the roots and taking half their minimum uses polynomial time and bit length.

If $ab$ is a hull edge and $p_+$ is on the side containing $S\setminus\{a,b\}$, any cycle through $ab$ on the positive side is counted by $E_+$, and $E_-=0$. The two counts thus give an exact edge-conditioned count on the **augmented** point set.

### Integer fixture and limit of the extraction

Use $S=((0,0),(6,0),(6,6),(0,6))$, edge $ab=01$, and $p_+=(3,1)$, $p_-=(3,-1)$, both labeled $4$. The complete canonical cycle lists are

| Point set | All polygonalizations | Using edge $01$ |
|---|---|---|
| $S$ | $0123$ | $0123$ |
| $S\cup\{p_+\}$ | $01234,01243,01423,03214$ | $01234,01243,01423$ |
| $S\cup\{p_-\}$ | $03214$ | none |

Run the verifier from this directory to reproduce these lists, check deletion of the probe, and test the signed identity on 120 seeded configurations with exactly one orientation sign change.

```sh
python3 verify_probe.py
```

Here the difference $4-1=3$ recovers the three augmented cycles using $01$, although the original point set has just one such cycle. The three positive cycles delete the probe to the same original cycle. Deletion can also create a crossing. Take the vertices $(-10,0),(10,0),(20,30),(-40,40),(50,70),(-20,30)$ in that order, and probe $(0,1)$ labeled $6$. The augmented cycle $0145263$ uses hull edge $01$. Deleting $6$ produces $014523$, where edges $45$ and $23$ cross. A hardness reduction through edge constraints still needs a way to translate augmentation multiplicities and impose a collection of constraints using polynomially many oracle calls.

## Why optimization hardness does not close the gap

[Fekete’s minimum- and maximum-area results](https://www.ibr.cs.tu-bs.de/users/fekete/hp/publications/PDF/2000-On_Simple_Polygonalizations_with_Optimal_Area.pdf) concern polygonalizations meeting an objective threshold. Their geometry supplies no immediate way to extract that subcount from $N(S)$.

[Itai, Papadimitriou and Szwarcfiter’s grid Hamiltonicity reduction](https://epubs.siam.org/doi/10.1137/0211056) gives another filtered family. Allow collinear consecutive vertices in this grid comparison. For integer lattice points, a tour of total length at most $n$ has $n$ unit edges, and unit horizontal and vertical lattice segments intersect only at shared lattice endpoints. Thus Hamilton cycles of the induced grid graph coincide with the length-at-most-$n$ polygonalizations. Stretching a unit square by a factor of two leaves its unique simple spanning polygon but changes its grid Hamilton-cycle count from one to zero. Any use of this reduction for the unfiltered count needs a mechanism that detects the length filter. In particular, the two-call probe identity above filters a single edge in an augmented configuration and supplies no such length mechanism by itself.

## Splitting a hull vertex gives an exact subtraction

Let $v$ be an exposed vertex of a general-position rational input $S$ with at least three points. Transform coordinates so that $v=(0,0)$ and every other point has positive height. This can be done with rational arithmetic of polynomial bit length: take the sum of two inward normals to the incident hull edges as the height functional, and its perpendicular as the horizontal functional. Clear denominators. Replace $v$ by $L=(-1/D,0)$ and $R=(1/D,0)$, with $D=2+2\max_{a\\in S}y_a$, and call the resulting set $T$.

**Bijection.** Contracting the edge $LR$ to $v$ maps the simple spanning polygons using $LR$ on $T$ bijectively to the simple spanning polygons on $S$.

Indeed each nonzero integer determinant $\operatorname{orient}(v,a,b)$ changes by at most $|y_b-y_a|/D<1$ when replacing $v$ by either copy. All signs for triples with at most one copy are preserved. In an adjacent-copy lift the edges to the rest of the cycle therefore retain every disjoint-edge crossing test from the contracted cycle. The edge $LR$ lies strictly below every edge with neither endpoint a copy. The only extra possible crossing is between the two attachments, one from each copy to one of the two original neighbors $a,b$. The quantities $x_a/y_a$ and $x_b/y_b$ differ by general position. Attach the smaller-ratio neighbor to $L$ and the larger to $R$. This choice is simple locally; the other assignment crosses. To see this directly, at the smaller of the two neighbor heights the two attachment segments have the horizontal order of the two original rays, because the signs of the two determinants with $a,b$ and a single copy are unchanged. At height zero their order is that of their copies. The horizontal difference varies affinely between these heights. Hence exactly one assignment avoids a crossing. This also proves that each simple adjacent-copy polygon contracts to a simple polygon.

Consequently the oracle difference $N(T)-N(S)$ counts exactly the polygons where the copies are **nonadjacent**. Removing the copies in such a polygon leaves two nonempty disjoint paths on the original non-root vertices, allowing isolated vertices as paths. The difference counts these configurations with their admissible attachments. This supplies a way to isolate a split at one exposed vertex. A hardness reduction would still have to encode the hard instances and control attachments at multiple vertices using polynomially many calls. No such reduction follows from the subtraction alone.

Run `python3 -B verify_split.py` to enumerate the actual fibers of contraction on 60 deterministic general-position integer inputs of sizes three through seven.

## Extracting all missing edges of a short hull chain

Keep the same transformed input. Let $q=|S|-1$ and replace the exposed vertex by $m$ ordered points on the horizontal supporting line in the open interval $(-1/D,1/D)$ around the origin. Write $F(m)$ for the unrestricted count, and $A_r$ for the count with $r$ replacement points when all edges between them are forbidden. Then, for every positive $m$,
$$
F(m)=\sum_{r=1}^{\min(m,q)} \binom{m-1}{r-1}A_r.
$$
In particular, $A_m$ can be computed with $m$ unrestricted oracle calls and polynomially many bit operations for $m\le q$. Equivalently, it is the $(m-1)$st forward difference of $F$ at 1. For $m>q$ it vanishes. For example, the second test in the verifier gives $F(m)=8+4(m-1)+\binom{m-1}{2}$.

**Proof.** Positions in the interval may vary while preserving their order. A determinant involving one replacement point and two external points keeps its original sign by the bound on $D$. A determinant involving two replacement points and one external point has sign fixed by horizontal order and positive height. The all-replacement triples are collinear. Thus the order and incidence tests determining simplicity are constant. An edge between nonconsecutive replacement points would contain a vertex in its interior.

For any polygon, partition the row into maximal blocks joined by consecutive row edges. If there are $r$ blocks, their lengths are a composition of $m$ into $r$ positive parts. Each block has two attachments to external points. The external neighbors are distinct: otherwise the block and that one neighbor would form a closed component, and there are at least two external points. Shrink each block to a distinct representative in row order. This produces a simple polygon with no row edges. In detail, crossings involving an external-external edge retain their determinant signs. For attachments at different blocks, their order at height zero and the signs of determinants with two external endpoints are preserved. Attachments sharing an external endpoint meet only there. Inside a block the two old attachments now share the representative. No edge passes through another representative since all non-row edges leave the supporting line. Between consecutive blocks in cycle traversal there is at least one external vertex, giving $r\le q$.

Conversely, choose any composition and expand the $r$ row vertices of an edge-free polygon into the indicated blocks. At each nonsingleton block the two attachments have exactly one crossing-free assignment to the left and right ends, by the horizontal-order argument for $L,R$. Tests involving different blocks are unchanged as above. The interiors of inserted row edges lie on the supporting line and meet no other edge. These operations are inverse on undirected edge sets. The number of compositions is the displayed binomial coefficient. Forward differences recover the coefficients because the forward difference of a binomial polynomial of positive degree is the one of degree one less. Intermediate integers have polynomial bit length by the factorial count bound.

**General-position oracle.** The unrestricted queries can also be made on strictly convex replacement chains. Choose equally spaced row points and scale to integers. Replace each row height by $x^2$ and each external height $y$ by $Hy$, where $W$ bounds the total horizontal span, $M$ bounds the absolute row abscissas and $H>1+3(W+1)(M+1)^2$. Each nonzero determinant retains its sign because its integer value after the height scaling has magnitude at least $H$ and the perturbation changes it by at most $3WM^2$. The previously collinear row triples turn strictly left in increasing order. Every consecutive chain edge is now supporting, by these signs. An edge skipping a chain vertex is impossible in a simple spanning polygon: some hull vertex lies on each open hull arc between its endpoints (one on the lower chain and one above), whereas hull vertices must be visited in cyclic order. With skipping excluded, row edges stay on the boundary; all other crossing predicates involving fewer than three row vertices are unchanged. An attachment from another row vertex cannot cross a consecutive supporting edge in either configuration. Thus exactly the same labelled cycles survive in both. All coordinate bit lengths and query sizes are polynomial in the input size and $m$.

Run `python3 -B verify_chain.py` to compare both geometries and the histogram for each possible block count, including a case with three blocks. The reduction removes a variable number of local edge constraints at a single exposed site. It still needs a hard source problem whose constraints can be realized in that geometry.

### Limit of interpolation at many sites

A generic simultaneous extraction of the first difference in each of $s$ independent chain lengths has an exponential evaluation cost, even when the unknown polynomial has total degree at most $s$. Here is a precise restriction on that approach. Over the rationals, consider a rule expressing that mixed difference at the origin as a fixed linear combination of evaluations, valid for **all** such polynomials. On homogeneous degree $s$ it extracts the coefficient of $x_1\cdots x_s$: a monomial survives only if every variable occurs, forcing all exponents to be one.

Put $d=\lfloor s/2\rfloor$. Form a matrix with rows indexed by $d$-element sets $I$ and columns by $(s-d)$-element sets $J$, applying the coefficient functional to $\prod_{i\in I}x_i\prod_{j\in J}x_j$. The matrix is one precisely for complementary pairs. It is a permutation matrix of rank $\binom{s}{d}$. A single evaluation in place of the coefficient functional gives an outer product of rank at most one. Any universal linear evaluation rule must therefore use at least $\binom{s}{d}$ evaluations. An argument exploiting additional geometric relations among actual counting polynomials is still possible. This rank bound alone makes no hardness claim for TOPP 16.

## Which individual edges can an unweighted point set forbid?

For any noncollinear input, a segment between two input points occurs as an edge of **some** polygonalization exactly when its relative interior is empty of input points and either at least one endpoint is strictly interior to the convex hull or the endpoints are consecutive among all points on the hull boundary. This describes the union of the edge sets of all polygonalizations.

Necessity follows from simplicity and the [cyclic order of boundary vertices](near-hull.md). For sufficiency, choose a strictly interior endpoint as pivot $a$ whenever possible, and denote the other endpoint by $b$. Start a polar sweep at the ray $ab$, proceeding in cyclic angular order. In the boundary-edge case choose a sense of rotation that starts at the extreme ray $ab$ and sweeps through the occupied half-plane. Visit the input points on each ray consecutively in increasing radial order, except for the last ray, which is visited in decreasing order. Join the initial and final points of the path to $a$. The first point is $b$ by the empty-interior condition. Distinct successive rays during the sweep are separated by less than a straight angle: for an interior pivot an empty semicircle would give a supporting line, and for a boundary pivot the angular range is at most a semicircle with noncollinear input. Thus every connector between two rays has its open segment inside their open angular sector. Different sectors have disjoint interiors, and connectors can meet a ray segment only at their intended end. The initial and closing pivot edges reach the nearest point of their respective rays. This yields a simple polygon through the requested edge, including when several points occupy one ray.

This criterion limits a direct transfer of [Eppstein's triangulation hardness reduction, §4.1 and Lemma 8](https://doi.org/10.4230/LIPIcs.SoCG.2019.33). There the prescribed boundary and holes of a polygon prevent vertices in separate gadgets from seeing one another. For TOPP 16 in general position, every pair incident to an interior vertex is an available edge of at least one solution. Adding further points in general position cannot make an existing interior vertex cease to be interior. A construction that needs such an edge to become individually impossible therefore requires a different mechanism. Simultaneous edge restrictions, collinear blockers, and reductions that separate contributions by multiplicity remain possibilities.

Run `python3 -B verify_edge_support.py` to compare the predicted union of edges with the union obtained by listing all simple cycles on each of the 466 subsets of a three-by-three grid of size at least three (wholly collinear sets have empty support).

### A single collinear blocker and its two perturbations lose the original edge count

Consider querying the unrestricted count on a general-position set $S$, on $S$ with the midpoint of edge $01$ added, and with that midpoint displaced slightly to either side. On the following two inputs the four answers, in that order, are **12, 33, 39, 37**. The number of original polygons using edge $01$ is **5** on the first input and **4** on the second. Thus even with the collinear query these four numbers alone do not determine the original edge count.

The verifier below gives the unscaled points in label order. It scales coordinates by 2000 before adding the probes. The positive probe lies on point 2's side of line $01$ in both examples. All other lines spanned by original points have the same strict side for the midpoint and the two displaced probes. Each original hull has four vertices and edge $01$ has one interior endpoint. The claim is about recovering a count from this particular oracle transcript; a reduction may exploit the input coordinates or choose other queries.

Run the following Python from the problem folder.

```python
from itertools import combinations
from count import count_by_residual_conflicts, orientation
from near_hull import boundary_and_interior
from verify_probe import cycles, has_edge

fixtures = [
    ([(0,7),(3,7),(4,4),(10,8),(1,6),(2,3)], (0,-3), 5),
    ([(7,8),(3,4),(5,4),(1,5),(8,0),(8,8)], (4,-4), 4),
]
for points, delta, expected in fixtures:
    p = tuple((2000*x, 2000*y) for x,y in points)
    hull, interior = boundary_and_interior(p)
    assert len(hull) == 4 and sum(v in interior for v in p[:2]) == 1
    q = tuple((x+y)//2 for x,y in zip(p[0],p[1]))
    plus = tuple(x+d for x,d in zip(q,delta))
    minus = tuple(x-d for x,d in zip(q,delta))
    assert orientation(*p[:2],plus) * orientation(*p[:2],p[2]) > 0
    for i,j in combinations(range(len(p)),2):
        if (i,j) != (0,1):
            assert all(orientation(p[i],p[j],q)*orientation(p[i],p[j],v) > 0
                       for v in (plus,minus))
    queries = (p,p+(q,),p+(plus,),p+(minus,))
    assert tuple(map(count_by_residual_conflicts, queries)) == (12,33,39,37)
    assert sum(has_edge(c,"0","1") for c in cycles(p)) == expected
```

## A single common weight suffices for a hardness reduction

For a marked edge set $M$ on the input points, consider the polynomial
$$
Z_{S,M}(t)=\sum_{C} t^{|E(C)\cap M|},
$$
summing over the ordinary undirected simple spanning polygons. This identifies a weaker simulation target than assigning independent weights to all marked edges.

Take the polynomially encoded integer point sets of [Itai, Papadimitriou and Szwarcfiter's grid-graph Hamiltonicity problem](https://doi.org/10.1137/0211056) and mark all unit-distance pairs. Its induced grid graph is Hamiltonian exactly when $[t^n]Z_{S,M}(t)>0$: a tour counted in degree $n$ uses only grid edges, and distinct unit lattice edges with disjoint endpoints cannot intersect. The degree is at most $n$. The $n$th forward difference starting at 1, divided by $n!$, gives this coefficient from the positive integer evaluations $1,2,\ldots,n+1$. The arithmetic costs polynomial bit time since every value is bounded by $n!(n+1)^n$. Thus exact evaluation with one common, polynomially bounded positive weight on marked unit edges is NP-hard under polynomial-time Turing reductions. If these evaluations could be computed with polynomially many polynomial-size ordinary polygonalization queries and polynomial additional bit work, a polynomial TOPP counter on rational inputs allowing collinearity would imply $P=NP$.

A related source is [Akitaya et al., Theorem 14](https://doi.org/10.4230/LIPIcs.SoCG.2019.9): deciding whether specified pairwise disjoint segments occur together in a simple polygonalization is NP-complete, even with four slopes. Mark those segments and take the coefficient in degree $|M|$ to test their joint occurrence in the source problem's coordinate model.

Both arguments stop at the same missing operation: evaluation at $t>1$. TOPP supplies $Z_{S,M}(1)$, which discards the markings. The one-chain interpolation proved above weights missing edges within one small exposed chain. The unit edges of a grid graph can lie throughout the interior. The rank obstruction for recovering a mixed multivariate coefficient does not apply to this univariate top-degree extraction. No construction here realizes the required common weight on an arbitrary grid.

## A polynomial baseline cannot hide the decision bit

On binary-rational inputs, the truncated count $\min(N(P),K)$ can be computed in time polynomial in the input bit length $L$ and the **value** of $K$. This is a consequence of the deterministic total-time enumeration bound in [Eppstein, Theorem 9 of the preprint](https://arxiv.org/pdf/2303.00147). It applies with collinearities. Handle wholly collinear and fewer-than-three inputs directly. The enumeration works on lists of input vertices and uses visibility, orientation, enclosure and ordering tests, all implementable in polynomial bit cost per polynomial-size reverse-search step on rational inputs (direct segment-by-segment tests suffice). Thus there is a fixed monotone polynomial bound $B(L,N+1)$ on total bit time, including printing all cycles.

Simulate the enumerator, counting outputs, for at most $B(L,K+1)$ steps. Return $K$ upon reaching $K$ outputs. If it finishes sooner, return the number actually seen. If the time limit expires before termination, the true count exceeds $K$: otherwise the total-time guarantee would already have forced termination. This complexity argument uses a bounding polynomial for the enumerator and does not assume polynomial delay. In particular, a polynomial upper bound on the baseline gives a polynomial decision procedure even when the larger counts on yes-instances are exponential.

Consequently, under $P\ne NP$, a polynomial reduction cannot detect an NP-hard yes/no property merely by comparing the unrestricted answer with a known polynomially bounded threshold. The statement extends to polynomially many adaptive polynomial-size queries if only polynomially capped counts are used. Exact large values, cancellations between large answers, or residues of large counts can still carry information. The argument does not decide general exact counting.
