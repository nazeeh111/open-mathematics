# Simultaneous hull-chain interpolation

Let $S$ be a rational point set in general position. Select $s\ge 1$ original hull vertices $V=\{v_1,\ldots,v_s\}$. Let $I$ be the $q$ strictly interior points of $S$. At each $v_i$, replace the vertex by $m_i\ge 1$ points on a short supporting line through $v_i$. The other points of $S$ stay fixed. Let $F(m_1,\ldots,m_s)$ count ordinary simple spanning polygons of this expanded set.

For a nonnegative vector $\mathbf d=(d_1,\ldots,d_s)$, let $A_{\mathbf d}$ count polygons when site $i$ has $d_i+1$ replacement points and no edge of any replacement chain is used. Here a chain edge joins consecutive points at that site. Then
$$
F(m_1,\ldots,m_s)=
\sum_{|\mathbf d|\le q} A_{\mathbf d}
\prod_{i=1}^s \binom{m_i-1}{d_i},
\qquad |\mathbf d|=\sum_i d_i.
$$

## Contraction and expansion

At every selected vertex, choose a rational supporting line with all other original points strictly to its inward side. Use a short rational interval centered at that vertex along the line. The intervals can be chosen uniformly before the lengths are specified. A determinant on three points from distinct original sites retains its sign for arbitrary choices in these intervals. With two points from a selected site, the determinant has the sign set by their order and the inward half-plane containing the third point. Three points from the same replacement site are collinear.

These properties follow by taking sufficiently short intervals. To obtain a polynomial bit bound, evaluate each relevant determinant at corners of the parameter box for its at most three moving points. Each determinant is affine in each parameter separately, so its extrema on the box are attained at corners. Halving a dyadic trial radius suffices in polynomial time. Indeed the nonzero center determinants and supporting-line evaluations are bounded below by inverse exponentials in the input bit length, and the polynomial coefficients of the determinant and supporting-line tests are bounded above by exponentials in that length. A rational tangent can be obtained by adding inward rational normals of the two original incident hull edges and rotating by a right angle. Choose equally spaced replacement points centered in the intervals. Each unselected hull vertex stays exposed by its original strict supporting line, using the same short-interval bound, and each original interior point is still strictly interior because the expanded hull contains the original one.

Simple polygons visit all hull boundary points in cyclic order. In particular, an edge between hull points must join consecutive boundary points. A nonconsecutive boundary pair either skips a collinear point or makes a chord with hull boundary points on both sides. In the latter case, the rest of the spanning polygon would have to cross the chord.

For each replacement chain in a polygon, contract each maximal block joined by chain edges to one point on the same supporting line, preserving the order of blocks. The resulting polygon avoids all chain edges and has $d_i+1$ points at site $i$ if exactly $d_i$ internal chain edges were absent. At one site, attachments from distinct blocks keep their crossing predicates on contraction, since determinants involving one row point and two outside points preserve sign and determinants involving two row points keep the sign of their order. Attachments sharing a vertex outside the row meet there only. An attachment from a row point and an edge whose endpoints both lie outside the row also retain their crossing predicate. Nonincident contacts involving a row point are excluded by the strict half-plane. An attachment edge cannot contain an outside vertex since its corresponding three-point sign is nonzero. The only disappearing crossing tests are between the two attachments of a block, which share a vertex after contraction. The two outside neighbors of a block are distinct, since otherwise that block and the shared neighbor would form a separate cycle. Each row has at least two outside vertices before and after contraction because $S$ has at least three noncollinear points. This rules out contraction to a two-vertex cycle.

Conversely, expand the $d_i+1$ vertices at site $i$ into consecutive blocks. Within a block of length greater than one, the two attachments have exactly one crossing-free assignment to its end vertices. In local coordinates with the row at height zero, compare the ratios of the horizontal coordinates of their neighbors to their positive heights, measured from $v_i$. The endpoint with smaller ratio must attach to the left. The sign order near the two external rays is fixed by the determinant involving those two neighbors and one row point. The horizontal difference between the two attachments is affine up to the smaller neighbor height. Thus the matching order at their bases is precisely the order that avoids intersection. This also applies when both external endpoints are in another row, because their determinant with any point of the current row has fixed nonzero sign. Added row edges lie on the supporting line. The other crossing and contact tests remain unchanged.

The arguments apply with all other rows fixed at any of their permitted lengths. Contract or expand one row at a time. Each vector of positive block lengths with sum $m_i$ has a unique expansion of a given reduced polygon. There are $\binom{m_i-1}{d_i}$ such vectors. Finally, each missing hull edge corresponds to a consecutive pair in the cyclic boundary order that is joined in the polygon by a nonempty path through interior points. The interiors of these paths partition $I$. Therefore at most $q$ hull edges can be missing, which also bounds the number of missing intra-chain edges.

## What the leading coefficient counts

Write $F_{\mathrm{diag}}(m)=F(m,\ldots,m)$. Its degree is at most $q$. In degree $q$, every missing hull edge lies within a selected chain and is replaced by exactly one interior point. For a map $f:I\to V$, draw the straight segment from each interior point $p$ to $f(p)$. Call the assignment admissible if the segments do not cross. Segments to the same site can meet there. Denote by $d_i(f)$ the number assigned to $v_i$. Then
$$
\Delta^q F_{\mathrm{diag}}(1)
=
\sum_{f\ \mathrm{admissible}}
\frac{q!}{\prod_{i=1}^s d_i(f)!}.
$$

To see this, fix $\mathbf d$ with $|\mathbf d|=q$. The reduced polygon for $A_{\mathbf d}$ uses every hull edge except the consecutive gaps within its rows. Each row gap is replaced by a two-edge excursion via one assigned interior point. Along any row, the assignments to its gaps must be in increasing angular order, by the same ratio comparison as for the endpoints of a single block. If two assignments are reversed, their attachments from distinct row vertices cross. If they respect that order, no same-row attachments cross, including those at adjacent gaps sharing one row point. For different sites, whether any two attachments cross is determined by the corresponding spoke crossing test. Its determinants involve four distinct original sites and their signs are unchanged. Other polygon edges lie on the hull. Thus $A_{\mathbf d}$ equals the number of admissible assignments with occupancies $\mathbf d$. The $q$th forward difference of the degree-$q$ diagonal polynomial is $q!$ times its leading coefficient. A product of binomial terms in degree $q$ has leading coefficient $1/\prod_i d_i!$.

The computation uses $q+1$ unweighted queries at lengths $1,\ldots,q+1$. The largest query has $|S|+sq$ points, and the finite differences have polynomial bit length. The collinear rows may be made strictly convex if the oracle requires general position. Orient each row tangent so that the inward side lies to its left. For signed tangent parameter $t$ add an inward displacement $\epsilon t^2$ along the inward normal. A positive rational $\epsilon$ of polynomial bit size can preserve each nonzero determinant of the finite query, by comparing its unperturbed magnitude with the coefficients of its perturbed polynomial. The only old zero triples are within one row and all of those now turn strictly left in row order. Consecutive row edges are still supporting because all vertices to their left before the perturbation remain there and all remaining vertices of their own row also turn strictly left. Every hull edge between distinct sites remains strictly supporting, since its determinant with every other vertex was nonzero. Thus the cyclic order of boundary vertices and membership of the old interior vertices are unchanged. For the latter, choose an enclosing triangle of old hull vertices for each interior point, taking any corresponding row representative where necessary. The three orientation signs defining strict containment are unchanged. Skipping a row vertex is impossible in both models, by the boundary order. Crossing tests that involve at least three vertices of a row between the two tested edges are irrelevant, since one of those edges would lie on the hull. All other crossing tests and forbidden vertex incidences coincide.

## Site weights

Take the common parameter to be $\ell$ and query lengths $m_i=1+w_i\ell$ for fixed nonnegative integer weights $w_i$. The same $q$th difference now gives
$$
B(\mathbf w)=\sum_{f\ \mathrm{admissible}}
\frac{q!}{\prod_i d_i(f)!}\prod_i w_i^{d_i(f)}.
$$
For polynomially bounded weights this still uses polynomial-size queries. Polynomially bounded signed integer weights can also be evaluated exactly: shift every weight by the same integer $z$, evaluate at $q+1$ successive $z$ values for which all shifted weights are nonnegative, and interpolate the degree-at-most-$q$ polynomial $B(\mathbf w+z\mathbf 1)$ back to $z=0$. These are weights on sites, common to all points assigned there. They do not provide a separate weight or an allowed-site restriction for a prescribed point-site pair.

## Two sites and a modular limit

With one site, every interior point goes there and there is one term. With two sites, the entire occupancy histogram is polynomial-time computable. Separate the interior points on the two open sides of the line through the sites. Segments on opposite sides cannot cross. Normalize the sites to $a=(0,0)$ and $b=(1,0)$, and reflect each side to $y>0$ for its own calculation. For a point $p=(x,y)$ write
$$
L(p)=x/y,\qquad R(p)=(x-1)/y.
$$
The segments $a p$ and $b p'$ cross if and only if $L(p)>L(p')$ and $R(p)>R(p')$. Their supporting lines meet at height $1/(L(p)-R(p'))$ when this is positive. Requiring this height to be smaller than both endpoint heights gives the two strict inequalities. Thus the set assigned to $a$ is an order ideal in the dominance order of $(L,R)$.

The maximal elements of an order ideal form an antichain, and conversely such an antichain determines an ideal. In increasing $L$ order, antichain elements have decreasing $R$. A dynamic program over sequences of these maximal points can count ideals by cardinality. On moving from maximum $u$ to maximum $v$, the newly included points are precisely those with $L(u)<L\le L(v)$ and $R\le R(v)$. All earlier maxima have $L\le L(u)$, and $u$ already includes any point with $L\le L(u)$ and $R\le R(v)$. A state records the final maximum and the size of the union accumulated so far. Include the empty ideal and convolve the two side histograms. This gives the weighted forward difference as well.

If $q$ is a positive power of a prime $p$, the weighted difference is congruent to $s$ modulo $p$. Indeed in characteristic $p$, $(X_1+\cdots+X_s)^q=\sum_i X_i^q$, so only the assignments concentrated at a single site contribute. Each concentrated assignment is admissible and contributes one. In particular, a power-of-two interior point count cannot separate configurations using parity of this diagonal coefficient.

For an unbounded number of sites, the coefficient gives a reduction from this weighted geometric assignment count to ordinary polygonalization counting. A [separate polynomial algorithm](spoke-count.md) evaluates this coefficient even for an unbounded number of sites. Consequently the leading coefficient does not establish hardness of ordinary polygon counting.

Run the exact fixture tests from this directory.

```sh
python3 -B verify_diagonal.py
```
