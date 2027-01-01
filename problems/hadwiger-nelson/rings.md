# Three colours near two unit circles

## The obstruction

Let $C_a$ and $C_b$ be unit circles with $1\le |a-b|\le 2$. **Every open neighbourhood of $C_a\cup C_b$ contains a finite unit-distance graph requiring at least four colours.** No regularity condition is imposed on the colour classes.

The idea is to follow a unit stick with its two endpoints constrained to the circles. An endpoint can turn around at a tangency. This connects two positions which the colour changes on a single circle would have to separate.

This is a local result. A colouring of the plane with six colours has yet to be shown to force three particular colours on such a neighbourhood. The distinction between an open neighbourhood and the two circles themselves matters.

The argument below uses the spectral rigidity and continuous factor results in [OpenAI, family 158, §§2–4](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/build/sections). For the measurable case the proof starts at “Visible points” and needs only elementary analysis and topology, including Plancherel's theorem and lifting paths on the circle. The geometric question is motivated by [Sokolov and Voronov, §6](https://arxiv.org/abs/2502.01958). Their map hypotheses are not used here.

## Local transfer

Write $S$ for the unit circle and $\sigma$ for uniform probability on $S$. A weak colouring of an open set $U$ is measurable and separates $x,x+u$ for $dx\,d\sigma(u)$-almost all pairs with both endpoints in $U$.

Suppose a bounded open set $U$ admits an arbitrary proper $k$-colouring. Enclose $U$ well inside an open period square of side $L$, so distinct periodic copies are more than one apart, and let $V$ be its periodic extension viewed on the torus $M=\mathbb R^2/L\mathbb Z^2$. In the starting colouring use the colour zero for unoccupied points. In the compact space below we allow any label outside the prescribed patch. Write $E$ for the complex algebraic numbers and $K=\{u\in E:|u|=1\}$. Consider the compact metrizable space of triples
$$
 (z,q,c)\in M\times S\times\{0,1,\ldots,k\}^{E}
$$
such that
* for $t\in E$, if $z+qt\in V$ then $c(t)\ne0$,
* at unit distances in $E$ no two identical nonzero labels occur.

These are closed constraints because $V$ is open and colour coordinates are discrete. The space is nonempty by periodic repetition and restriction. Translation by $h\in E$ changes the tags to $(z+qh,q)$ and relabels $t$ by $c(t+h)$. Reindexing by $u\in K$ changes the tags to $(z,qu)$ and relabels $t$ by $c(ut)$. These transformations preserve the conditions. The group they generate is amenable, so take an invariant probability as in family 158. Conditional on $q$, the first tag is uniform on the torus. Indeed, disintegration gives invariance under the countable dense subgroup $qE$ simultaneously for almost every $q$.

For the nonzero root indicators $f_i=1_{\{c(0)=i\}}$, take their conditional expectations $p_i$ on the factor with continuous translation orbits in $L^2$. Exactly as in the proof of Proposition 4.2 of family 158, $f_i-p_i$ is rotation-fixed and has translation spectral measure supported off the ordinary characters. The rigidity theorem makes that measure a multiple of Haar, so it contributes zero at every nonzero algebraic displacement. The mixed terms vanish by orthogonality. Hence $p_i\ge0$, $\sum_i p_i\le1$, and
$$
 \langle T_xp_i,T_{x+u}p_i\rangle=0
 \quad(x\in\mathbb R^2,\ u\in S)
$$
by strong continuity and density. The torus function $1_V(z)$ is in the continuous factor by translation continuity in $L^2(M)$ and dominated convergence in $q$. Since $\sum_i f_i\ge 1_V(z)$, positivity and continuity give
$\sum_i T_xp_i\ge 1_V(z+qx)$ in $L^2$ for every real $x$. Jointly measurable versions exist by strong continuity, for instance by piecewise constant approximation on compact sets and subsequence convergence in product measure.

By Tonelli and exhaustion, some sample has total mass one at almost every $x$ in its tagged open set and no common positive label on almost every internal unit pair. Choose the least positive label, assigning an arbitrary label on the null remainder. Inside a single lifted copy, undo the rigid motion. This gives a weak colouring of $U$. The tag was necessary to preserve the shape under averaging.

## Visible points

Let $U$ now be open with a weak three-colouring. Use Borel representatives $a_i$ of its indicator functions, extended by zero outside $U$. Put
$$
 W=\{x\in U:(x+S)\cap U\ne\varnothing\}.
$$
This is open. Let $H_i$ be the closed essential support relative to $U$. For $x\in U$, define an undirected graph $G_x$ on the three labels. Include the edge $ij$ if in every sufficiently small ball $B$ about $x$ there are arbitrarily small nonzero translations $h$ for which the area of $ij$-transitions in $B$ (either order between $z$ and $z+h$) is at least $c_B|h|$ for some fixed $c_B>0$. This is the local version of the transition graph of family 158. Edge loci are relatively closed by ball inclusion and every endpoint is in the support at $x$.

**Connectivity.** All the colours supported at $x$ belong to a single component of $G_x$. Otherwise take a cut separating two such colours with all crossing edges absent. On a common smaller ball the $L^1$ translation difference of the indicator of one side is $o(|h|)$, by summing over the finitely many absent edges. Testing directional difference quotients against compactly supported smooth functions shows that its distributional gradient is zero. Thus it is almost everywhere constant in the ball, a contradiction.

**Forcing.** If $ij\in G_x$ and $k$ is the remaining label, there are centers $x_n\to x$ such that on each open arc $I$ with $x+\overline I\subset U$,
$$
 a_k(x_n+e)\longrightarrow 1\qquad\text{in }L^1(I).
$$
The centers can be taken from any specified conull set. Here is the estimate to justify this assertion. For $Sf(z)=\int f(z+e)\,d\sigma(e)$, with the operator distinguished from the circle by its argument, one has locally
$$
 \|S(a_i-a_i(\cdot+h))\|_{L^2(B)}=o(\sqrt{|h|}).
$$
Cut off on a fixed larger ball. The Fourier transform of circle measure is $O((1+|\xi|)^{-1/2})$ by splitting off angular intervals of length $|\xi|^{-1/2}$ about the two stationary points and integrating by parts on the rest. In Plancherel's formula after squaring and dividing by $|h|$, the extra multiplier is bounded by a constant times
$\min(|h|^2|\xi|^2,4)/((1+|\xi|)|h|)$, uniformly bounded and tending pointwise to zero. Apply dominated convergence.

On a transition the first and second centers have zero circular mass of their own colours almost everywhere, so the combined circular mass of $i,j$ at the first center is bounded by the sum of the two absolute translation differences of their circular means. Its average over the transition set tends to zero by Cauchy–Schwarz and the area lower bound. For balls shrinking to $x$, choose the translations separately in each ball, then choose a good first center there with combined mass tending to zero. The assertion follows.

**Exclusion.** For $ij\in G_x$, any $e\in S$ with $y=x+e\in U$, and $s\in S$ nonparallel to $e$, one has
$$
 y+s\notin H_k
$$
whenever $y+s\in U$. Indeed choose $I$ as above about $e$ and an arc $J$ about $s$ small enough that $(v,w)\mapsto x+v+w$ is a diffeomorphism on $I\times J$ with Jacobian bounded away from zero. At each chosen center require, for almost every $(v,w)$, that $a_k(x_n+v)a_k(x_n+v+w)=0$. This is a conull choice by Fubini. Forcing on $I$ implies that the integral of the second factor alone tends to zero. That factor converges strongly in $L^1(I\times J)$ by change of variables and local $L^1$ translation continuity. Thus the image of $I\times J$ has zero $k$-area, proving exclusion in an open neighbourhood.

Two consequences are decisive.
1. At each $x\in W$, $G_x$ is a forest. If all three edges were present, a neighbour $y=x+e\in U$ and an $s$ near but not parallel to $-e$ would give a point near $x$ outside all three supports.
2. For $x,y\in U$ at distance one, $G_x$ and $G_y$ have no common edge. If they shared $ij$, choose a short closed arc of $s$ near $x-y$ but avoiding its line, with $y+s\in U$. Exclusion from $x$ removes $H_k$ on this compact arc and a neighbourhood. Forcing at $y$ would give mass tending to one there. In this last argument the chosen centers can be required to sample the complement of the essential support with zero $k$-mass by Fubini.

We also use that if $i$ is supported at $x$, then no unit neighbour $y\in U$ can have support consisting only of $i$. Otherwise a whole ball about $y$ is essentially $i$, and all centers sufficiently close to $x$ see an arc of positive $i$-mass almost everywhere by Fubini, contradicting weak properness.

## A continuous circle map

**Lemma.** On any compact $X\subset W$ there is a continuous $F:X\to\partial\Delta^2$ separating all unit pairs in $X$. Here the boundary of the triangle has its three vertices named for the colours.

For $\delta>0$ small let $D_x$ contain the edges occurring anywhere in the closed $\delta$-ball about $x$. These edges vary upper semicontinuously on $X$ by compactness. By making $\delta$ small enough the following hold simultaneously.
* Each $D_x$ is a forest and unit neighbours have no common edge.
* If label $i$ is incident to two edges of $D_x$, then for any $y\in X$ at distance one from $x$, the closed $\delta$-ball about $y$ misses $H_i$.

For the first assertion pass to a convergent subsequence of any violations with $\delta\downarrow0$ and use the preceding two consequences. For the second, a limit violation gives two edges incident to $i$ at $x$ and $i$ supported at $y$. No edge at $y$ can touch $i$. By connectivity $y$ has only that label, which was just excluded.

Take the three masses $p_i(x)$ on a disk of radius $r<\delta$ about $x$, normalized by area. They are continuous. For all sufficiently small $r$ their positive labels lie in a single component of $D_x$ uniformly on $X$. Indeed a countersequence would limit to a point $x_*$ with two supported labels separated in $D_{x_n}$, whereas $D_{x_n}$ contains $G_{x_*}$ eventually. Also $p_i(x)+p_i(y)\le1$ at every unit pair. For almost every displacement direction integrate weak properness over the disk translated to its two positions. The conull set of directions can be fixed independently of the disk by Fubini, and continuity extends the inequality to every direction.

Use the unique tree paths between the positive labels. For a single label or two adjacent ones keep their barycentric combination. On a path $j-i-k$ put mass $(p_j-p_k)_+$ at $j$, $(p_k-p_j)_+$ at $k$, and the remainder at $i$. This gives the same rule on every subtree. The resulting $F$ is continuous. Indeed on any converging sequence pass to a subsequence with constant graph contained in the limit graph. The limit weights lie in the same component used on the subsequence, whose paths stay unique in the larger forest. The formulas agree there.

If $F(x)=F(y)$ at a unit pair, equality in the interior of an edge would require a shared edge. Equality at a vertex $i$ requires $p_i=1$ at both ends unless $i$ is a middle vertex at one end. The former is impossible by the disk inequality. In the latter case $p_i$ vanishes at the other end and $i$ cannot be a middle vertex there since no edge is shared. This proves the lemma. Moreover $F$ tends in planar Lebesgue measure to the original vertex labels as $r\downarrow0$ since the rule moves a vector close to a vertex only a small amount.

## Rolling the stick

Identify $\partial\Delta^2$ with $\mathbb R/\mathbb Z$ by sending consecutive vertices to $0,1/3,2/3$ and interpolating along edges. Suppose $1<d=|a-b|<2$. Take $X=C_a\cup C_b$, so every point is visible. The space
$$
 L=\{(x,y)\in C_a\times C_b:|x-y|=1\}
$$
is connected. Its first projection is the closed arc $|x-b|\le2$ on $C_a$. The distance to $b$ is never zero. The two solutions
$$
 y=(x+b)/2 \ \pm\ \sqrt{1-|x-b|^2/4}\;J(x-b)/|x-b|
$$
are continuous on that arc and meet at its endpoints, where $J$ means rotation by a right angle. The second projection is also a proper arc by symmetry.

Choose a common point $p$ of the circles. Lift $F$ to real functions $f_a,f_b$ on the two projected arcs, matching their values at $p$. Let $q_-,q_+$ be the two points of $C_a$ at unit distance from $p$, obtained by rotating by $-60^\circ$ and $60^\circ$ about $a$. The arc of $120^\circ$ through $p$ lies in the first projection. In fact every point of that arc is within one of $p$ and hence within two of $b$.

Move a directed unit chord on $C_a$ from $(q_-,p)$ to $(p,q_+)$. The real difference of the lifts at its endpoints never takes an integer value. Therefore $f_a(p)-f_a(q_-)$ and $f_a(q_+)-f_a(p)$ have the same strict sign. But $f_a(x)-f_b(y)$ is also continuous and avoids the integers on the connected set $L$. At $(q_-,p)$ and $(q_+,p)$ it has opposite signs. This is impossible.

We may always intersect the given neighbourhood with a large open ball containing both circles before using local transfer. An open neighbourhood for $d=1$ or $2$ also contains two whole unit circles with center distance strictly between one and two by compactness and a small displacement. Apply the preceding proof. Compactness of the product of finite colour sets now gives a finite obstruction, since the failure of all finite obstructions would give a proper three-colouring of the neighbourhood. This last step asserts existence and gives no vertex count.
