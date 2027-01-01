# Passing to open colour patches

**Claim.** For each positive integer $k$, the following are equivalent in the Euclidean plane.

1. There exists an arbitrary proper $k$-colouring at distance one.
2. There exists a Lebesgue measurable $k$-colouring which separates the endpoints of almost every unit segment, for area times uniform direction.
3. A dense open set is the disjoint union of $k$ open sets, each avoiding distance one.
4. There exists a proper $k$-colouring of the entire plane which is locally constant on a dense open set.

Empty colours are allowed. The same map need not witness the different assertions. In particular a dense open subset need not have full area.

The first implication, for arbitrary colourings, is [OpenAI, family 158, Proposition 4.2](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/build/sections/transfer.tex). We give the remaining implications below.

## Two circular averages

Let $\sigma$ be uniform probability on the unit circle $S$, and put
$$
 Mf(x)=\int_S f(x+e)\,d\sigma(e).
$$
Take bounded Borel functions, with values in $[0,1]$ unless otherwise indicated. For any finite list $f_1,\ldots,f_m$ and any continuous compactly supported function $\phi$,
$$
 M\left(\phi\prod_{j=1}^m Mf_j\right)
$$
is continuous, even when the individual $Mf_j$ are discontinuous. In fact for fixed $x$ the integral of $|Mf_j(x+h+e)-Mf_j(x+e)|$ over $e$ is bounded by
$$
 \iint |f_j(x+h+e+v)-f_j(x+e+v)|\,d\sigma(e)\,d\sigma(v).
$$
The sum $e+v$ has an integrable density since the sum map has nonsingular derivative off the parallel pairs, a null set. Cover the regular set by countably many patches of invertibility and apply change of variables. Truncating the density at a large constant, then using local translation continuity in $L^1$, gives convergence to zero. Telescope the product, using the uniform continuity of $\phi$. The empty product causes no difficulty.

## Enlarge the colour classes

Take Borel representatives forming a partition in assertion 2. A change on a plane-null set affects a product-null set of segments by translation invariance. Each starting class $A$ satisfies $M1_A=0$ almost everywhere on $A$. Enlarge it separately to a Borel set $B$ with
$$
 B=\{x:M1_B(x)=0\}\qquad\text{modulo plane-null sets}.
$$
To do so, enumerate a countable open cover by balls of diameter less than one. At each step adjoin all points of the next ball at which the circular average of the current set vanishes. No two new points are a unit apart. New-to-old conflicts have product measure zero, and so do old-to-new conflicts by the measure-preserving reversal $(x,e)\mapsto(x+e,-e)$. Take the increasing union. Every pair in the union belongs to some finite stage. Every point having final average zero already had average zero at its ball's stage. This proves the claimed saturation.

Write $B_i$ for these enlarged sets, which still cover the plane and may overlap. Put $\tau(x)=\{i:x\in B_i\}$ and $E_P=\{x:\tau(x)=P\}$ for each nonempty subset $P$ of the labels. Write $H_P$ for the closed essential support of $E_P$, consisting of the points in whose every ball $E_P$ has positive area. Each $E_P$ is contained in $H_P$ up to a null set by second countability. Write $K_i$ for the closed essential support of $B_i$.

Delete all the boundaries $\partial H_P$ from the plane. Their union is closed and nowhere dense since there are finitely many types. On each connected component $V$ of the remaining dense open set, the family
$$
 \mathcal P_V=\{P:V\subset H_P\}
$$
is nonempty, and its members are exactly the types occurring on positive area in every nonempty open subset of $V$. All other types together have zero area in $V$. The components are open since the plane is locally connected.

## The choice on a patch

Choose an inclusion-minimal $P\in\mathcal P_V$ and any $i\in P$. Then $V\subset\operatorname{int} K_i$. We prove the stronger exclusion
$$
 (V+S)\cap\operatorname{int} K_i=\varnothing. \tag{1}
$$

Take a nonnegative continuous function $\phi$ with compact support in $V$, and set
$$
 g=\phi\prod_{j\notin P} M1_{B_j}.
$$
This function is strictly positive almost everywhere on $E_P\cap\{\phi>0\}$ by saturation. For almost every root $y\in B_i$ and almost every $e\in S$, the endpoint $x=y+e$ is outside $B_i$. If $\phi(x)>0$, the type of $x$ must, up to a product-null set, belong to $\mathcal P_V$. It cannot be contained in $P$, since it lacks $i$ and $P$ is minimal. Thus it contains some $j\notin P$, so $M1_{B_j}(x)=0$ almost everywhere on these pairs. All endpoint exceptions here pull back to product-null sets by translation invariance. Hence $Mg=0$ almost everywhere on $B_i$. By the two-average argument $Mg$ is continuous and therefore vanishes on all of $K_i$.

If $x_0\in V$ and $y_0\in\operatorname{int}K_i$ were a unit apart, take an open ball $D$ about $y_0$ inside $K_i$. There is an open ball $N$ about $x_0$ inside $V$ on which $M1_D>0$, by moving a small arc of directions. Choose $\phi$ positive on a smaller ball there. Since $E_P$ has positive area in this smaller ball, reversal gives
$$
 0=\int_D Mg(y)\,dy=\int g(x)M1_D(x)\,dx>0,
$$
a contradiction. This proves (1).

Assign the chosen label throughout each component. Any two points with that label lie in $\operatorname{int} K_i$, so (1) separates all unit pairs on the dense open set. This proves assertion 3.

## Complete the boundary

Let the open patches in assertion 3 be $U_i$, with dense union $U$. Require every point $x$ to receive a label $i$ for which $x\in\overline{U_i}$. For a finite set $F$ of points, the intersection $\bigcap_{x\in F}(U-x)$ is dense open. Choose translations tending to zero from it. The induced proper colourings of $F$ have a constant subsequence and each resulting label satisfies the closure requirement. All finite restrictions of the vertex and edge constraints are thus satisfiable. Compactness of the product of the finite discrete colour sets gives a proper assignment on the whole plane. At a point of $U_i$ only that label satisfies the closure requirement, so the new assignment retains every prescribed patch. This proves assertion 4, which implies assertion 1 immediately.

## What the reduction gives geometrically

Put $C_i=\overline{U_i}$. These sets form a closed cover. No point of $U_i$ is a unit away from $C_i$. Otherwise approach the latter point by points of $U_i$ and translate both endpoints by the same small vectors. Consequently for any connected $L\subset C_i$ the open set
$$
 \Delta(L)=\{z:\text{there exist }u,v\in L,\ |z-u|<1<|z-v|\}
$$
misses $C_i$. Indeed every point of this open set is at distance one from $L$ by the intermediate value theorem, and an open set missing $U_i$ misses its closure. Thus every connected component of $C_i$ has diameter at most one, by testing one endpoint of a purported larger diameter. These statements concern the actual closed sets, including all boundary points. They do not say that $C_i$ is itself independent.
