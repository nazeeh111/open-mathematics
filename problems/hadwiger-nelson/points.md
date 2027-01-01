# Turning the wave towards the graph

**Theorem.** Every set of at most **11,160 points** of the Euclidean plane admits a six-colouring separating all pairs at distance one.

An unexpected connection makes a directional repair useful. If many pairs are more than two apart, many unit circles about the vertices cannot intersect. This improves a crossing-number estimate. Otherwise the graph tends to have more neighbours on one side of a vertex than on the other. This asymmetry can guide the colour assigned near a boundary. We quantify the trade-off, retaining the dependence between its two sides.

The proof uses [Hungerländer, Theorem 1](https://arxiv.org/abs/2612.44886) for the crossing number of a simple graph. It adapts the circle drawing and the forest of simultaneously blank vertices of [O'Neill, Kirkby, Astra and Fable](https://charlesponeill.com/maths-releases/hadwiger-nelson/), who obtain 10,689 vertices. We retain the holes of their partial construction. The rule outside the holes will depend on the directions in the given graph. The proof below gives the forest estimates it needs and a new computation of their constants.

## Two geometric statistics

Suppose the assertion fails. Delete vertices of degree less than six successively. A proper colouring could be extended back in reverse order. Add isolated points sufficiently far apart and from all previous points to bring the total to $n=11160$. Consider the graph of all unit pairs. Its edge count $m$ is at least 315529 by [the edge theorem](star.md). Write $d_v$ for the degree of $v$, $L$ for the number of **ordered** pairs of points at distance greater than two, and
$$
 V=n(n-1)-840(m-22n+253)+m-2m^2/n,\qquad H=V-L .
$$
Then
$$
 \tfrac12\sum_v(d_v-2m/n)^2\le H. \tag{1}
$$

Indeed on the unit circle about each non-isolated vertex draw the arcs between cyclically consecutive neighbours. Each circle has at least three marks. This gives $2m$ arcs without loops and with multiplicity at most two since two points have at most two common unit neighbours. There are at most $n(n-1)-L$ circle intersections counted by pairs of circles and points, and $\sum_v\binom{d_v}2$ of them occur at marked points. The number of interior intersections, counted by pairs of arcs, is at most the difference. This bounds the crossings in a drawing after resolving multiple intersections and tangencies. In small disjoint disks about such points, reconnect the incident arcs in pairs by chords in general position. Two chords need cross at most once. Small changes at shared endpoints separate incident arcs without introducing crossings. We need no assumption on general position in the input.

Keep one edge of each doubled pair uniformly and each single edge with probability $1/2$, independently between classes. The simple graph retained has expected size $m$, and expected crossings at most one quarter of the interior-intersection bound. The cited linear inequality with parameter 21 gives at least $\binom{21}2(e-22n+\binom{23}2)$ crossings on $e$ retained edges. Taking expectations proves (1).

Let
$$
 Z_v=\sum_{u:\,|u-v|=1}(u-v),\qquad
 T=\frac1{2m}\sum_v |Z_v|,\qquad f=L/n^2 .
$$
The statistic $T$ measures the mean directional imbalance, with degree weighting. We claim
$$
 T\ \ge\ \tfrac14\left(1-2f-2\sqrt{\frac{nH f(1-f)}{4m^2}}\right). \tag{2}
$$

For an anchor $a$ among the points define $P_a(v)=(v-a)/\max(2,|v-a|)$. The map is one half of metric projection onto the radius-two disk in translated coordinates. It is monotone, so
$$
 (P_a(v)-P_a(u))\cdot(v-u)\ge0.
$$
For example the two variational inequalities for nearest points, added together, even bound the left side below by $2|P_a(v)-P_a(u)|^2$. For a unit edge with both ends within two of $a$ the left side equals $1/2$. Summing over edges gives $-\sum_v P_a(v)\cdot Z_v\le2mT$. At most $\sum_{v:\,|v-a|>2}d_v$ edges fail the distance test.

For independent uniform vertices $v,a$ put $F(v,a)=1_{\{|v-a|>2\}}$ and $r(v)=\mathbb E_a F(v,a)$. Then $\mathbb E r=f$ and $2\operatorname{Var}(r)\le f(1-f)$. Indeed the centred functions of $v$ and of $a$ obtained by subtracting $f$ from $r$ are orthogonal, and subtracting their sum from $F-f$ leaves a function orthogonal to both. By (1) and Cauchy–Schwarz,
$$
 \frac{\sum_v d_v r(v)}{2m}
 \le f+\sqrt{\frac{nH f(1-f)}{4m^2}}.
$$
Average the anchor inequality to get (2).

## Holes and a forest

Use the [tile coordinates of the edge proof](star.md) with $w=923111560246/10^{12}$. Only this subsection uses the name $D$ for a separation distance. Put
$$
 A=.0053,\quad D=.007348,\quad h=.0073 .
$$
Use the left profile $\ell$ of the partial wave $W_V$ of O'Neill et al. The 18 integer ordinates in [the checker](checks/points.py) are in units $10^{-12}$ at heights $0,.00054,\ldots,.00918$. Interpolate linearly, then continue by zero through $1/4$, reflect about $1/4$ and repeat with period $1/2$. Across each vertical tile boundary leave the hole $|u|<\ell(y)$ at local height $y$, taking the horizontal coordinate relative to that boundary. Thus the holes are translates of
$$
 O=\{(x,y):|y|\le.00918,\ |x|\le\ell(y)\}
$$
by the lattice generated by $(2w,3/4),(0,1/2)$. Its cell area is $w$. Endpoints on null sets can be ignored under random placement of the finite graph. Let $q$ bound the blank fraction. Constants used below are
$$
 \begin{array}{rlrl}
 q&=.000071152801254159,& B&=.0000001125,\\
 C&=.00001597,& E&=.00000303,\\
 \alpha&=.830,&\beta&=.125.
 \end{array}
$$

Take a maximal subset $R$ with all distances greater than $A$, and in it a maximal subset $D_*$ with all distances greater than $D$. Each point outside $R$ has a parent in $R$ within $A$, each point of $R\setminus D_*$ a parent in $D_*$ within $D$. Write $s,j$ for the two counts of points with parents, in that order. As before use a uniform rotation followed by a uniform translation modulo the full period lattice. For each head vertex consider as incoming edges its parent edge and all unit edges from a tail in $R$ directed within angle $h$ of the upward vertical. Keep one incoming edge with both ends blank if there is any, calling the resulting set $F_0$.

This is a forest. Order each point by its root's height after rotation, then by its depth in the parent system. Along a parent edge depth increases and the root is unchanged. Along a unit edge the root height increases by at least $\cos h-A-2D>0$. A cycle would have a last point with two incoming edges.

Here is the bound we need:
$$
 \mathbb E|F_0|\ \ge\
 sC+j(E-13B)+B\left(m-\sum_v b_v d_v\right), \tag{3}
$$
where $b_v=\alpha$ off $R$, $b_v=\beta$ on $R\setminus D_*$ and $b_v=0$ otherwise.

For fixed rotation, two points with displacement $t$ are blank together with probability at least $|O\cap(O+t)|/w$. We may first subtract any hole lattice vector from $t$. The overlap is even and nonincreasing in the absolute value of each coordinate, as seen by slicing the two symmetric intervals in the corresponding direction. Write $p(\xi,\eta)$ for this overlap fraction at nonnegative coordinates. For an incoming unit edge at angle $t$ from vertical, subtract $(0,1)$ and use $p(|t|,t^2/2)$. On $[0,h]$ use a nonincreasing step lower bound $g$ to this function. Write $B_0=(2/\pi)\int_0^h g\ge B$.

For the first and second types of parent edge cap the overlap lower bound respectively at $M_1=.0000261$ and $M_2=.0000072$. Their mean capped lower bounds over orientation are at least $C,E$ respectively. For vertices without parents take cap zero. The ratios $\int_0^h(g-M_i)_+/\int_0^h g$ are at least $.340,.750$, respectively. These claims are verified below.

At a head with cap $M$ and parent lower bound $c\le M$ (zero if absent), the probability of retaining an edge is at least
$$
 c+\sum_i(g_i-M)_+-\sum_{i<i'}'\min(g_i,g_{i'}),
$$
where $g_i=g(|t_i|)$ for incoming unit edges, and the prime counts only pairs of tails at distance less than $D$. Indeed, after restricting double-blank events to the stated lower probabilities by nonatomicity of the translation law, use the larger of $c$ and the two-term inclusion-exclusion lower bound on their unit-edge union. If any $g_i>M$, the truncated part $\sum_i\min(g_i,M)$ covers $c$. Otherwise the claim is immediate. Two simultaneously blank tails at one head have horizontal separation at most $2h$, so they lie in the same hole column. Their vertical separation is at most $h^2/2$. Thus their distance is at most $\sqrt{4\ell(0)^2+h^4/4}<D$.

The number of relevant tail pairs in $R$ is at most $13j$. One endpoint must lie in $R\setminus D_*$. Open disks of radius $A/2$ about that point and its neighbours within $D$ are disjoint in a disk of radius $D+A/2$, and $(1+2D/A)^2<15$. Each pair has at most two common unit neighbours. For each head its mean collision cost is at most $B_0/2$, by dropping one of the two constraints and integrating the other. Thus total collision cost is at most $13jB_0$.

For a directed unit edge the mean positive part after the cap is $B_0/2$ times the tail eligibility indicator times the head's retention ratio. The product is at least one minus the ineligibility indicator and minus the loss in the ratio. Adding both orientations gives the lower bound $B_0(m-\sum_v b_vd_v)$ in total. Together with collisions we can use $B$ instead of $B_0$ whenever the combined coefficient is nonnegative. For a negative coefficient retain the parent bound alone, valid since a double-blank parent guarantees retention of some incoming edge. This proves (3).

## Choosing a label after seeing the directions

Leave only the specified holes blank. At distance at most $.82$ horizontally from a vertical tile boundary, use the adjacent tile label on that side, as in the complete wave. The unassigned points are in the middle strips
$$
 2wi+.82<x<2w(i+1)-.82.
$$
There are no conflicts between assigned points. Copies with the same label in the same column have diameter at most $\sqrt{.82^2+.5^2}<1$ within one row and vertical gaps at least one between relevant rows. Copies in different columns have horizontal gap at least $2w-.82>1$. For a middle-strip point allow either incident tile label for that column at its actual height. There can be no conflict between any two such points, even after these choices. Each strip has width $2w-1.64<.21$ and distinct strips have gap $1.64$. The same vertical row argument applies. Hence only edges with **one** endpoint in a middle strip need be counted.

By the reflections and translations in [the edge proof](star.md) we may work in the first column with $0<y<1/8$. In particular reflection exchanging the families together with a height reflection folds each half-height cell to four copies of this range. Equivalently reflecting about a vertical boundary exchanges the two families and takes the local height to its translate by $1/4$ modulo $1/2$. The area factor is $4/w$ since each hole lattice cell contains one strip cut into four height ranges. All directions and vector sums are taken in these reflected coordinates.

At a vertex $v$ in such a strip, choose a threshold $r$ at height $y$. Assign $A_0$ for $x<r$, $B_0$ for $x>r$. We will use thresholds in $[.867,.979]$ with $2w-r<.98$. For a number $\tau$ between zero and $T$, define $h_v$ to be $\tau/T$ times the horizontal component of the rotated and reflected $Z_v/|Z_v|$, or zero if the denominator vanishes or $T=0$. Choose the threshold $r_+(y)$ with probability $(1+h_v)/2$ and $r_-(y)$ with probability $(1-h_v)/2$. This is an auxiliary random choice at the vertex. No independence of bad edges is required.

Under translation the root is uniform and independent of rotation. For a fixed displacement angle $\theta$ of an incident edge in the local coordinates, summing its conditional weights over the $d_v$ incident edges gives
$$
 \tfrac12(d_v\pm(\tau/T)|Z_v|\cos\theta).
$$
Indeed subtract the original angle of each edge from the original argument of $Z_v$ and sum the cosines and sines of the resulting differences. The sums are $|Z_v|$ and zero. A reflection changes the sign of the sine sum only. Summing over all vertices therefore gives $m(1\pm\tau\cos\theta)$. When $T=0$ use $\tau=0$.

Put $u=1/2-y,\ v'=1/4+y,\ l=1/4-y$ and $Q(z)=\sqrt{1-z^2}$. The following table bounds conflict intervals in the horizontal root coordinate. The variable $z$ is the magnitude of the vertical displacement, and $t$ the distance into the contacted row measured vertically from its nearer specified end. Each row contributes the positive part of the last entry.
$$
 \begin{array}{c|c|c|l}
 \text{root choice}&\text{direction}& z &\text{length before truncation}\\\hline
 A_0&\text{left up}&u-t&r-Q(z)-\ell(t)\\
 B_0&\text{right down}&v'-t&2w-r-Q(z)-\ell(t)\\
 B_0&\text{right up}&l-t&2w-r-Q(z)-\ell(t)\\
 A_0&\text{right down}&v'+t&r-2w+Q(z)-\ell(t)\\
 B_0&\text{left up}&u+t&Q(z)-r-\ell(t)
 \end{array} \tag{4}
$$
For instance the fourth row hits $A(1,-3)$ and requires $x+Q(z)>2w+\ell(t)$. The fifth hits $B(-1,3)$ and requires $x-Q(z)<-\ell(t)$. The first three are contacts in the same column. The missing same-column downward case for $A_0$ has $z\le1/8$ so $Q(z)>.99$. The other next-column cases for $A_0,B_0$ would require $z\ge3/4-y$ or $z\ge1/2+y$ respectively. They are excluded by $2w-r>.8661$ and $r\ge.867$. Further columns and other copies in height are out of range. These checks use only contacts with the fixed parts of the tiles.

Use only $0\le t\le.08$. At the upper end the lengths before truncation are nonpositive for the thresholds constructed below, and thereafter decrease because $\ell$ is zero and the respective $Q$ terms are monotone until the contacted row ends. For $e=1$ on rightward steps and $e=-1$ on leftward steps define $I_\sigma$ as the sum over (4) of
$$
 \int_0^{1/8}\int_0^{.08}
       [\text{length before truncation at }r_\sigma(y)]_+
       \left(\frac1{Q(z)}+\sigma\tau e\right)\,dt\,dy ,
 \qquad \sigma=\pm1 .
$$
Here $dt/Q(z)$ is angular measure, and the horizontal component of the unit displacement is $eQ(z)$. Thus the expected number of nonblank monochromatic edges is at most $m p_\tau$, where
$$
 p_\tau=\frac{2}{\pi w}(I_++I_-). \tag{5}
$$

## The final inequality

In every placement the number of blanks minus the size of the blank forest plus the number of monochromatic edges is at least one. Indeed any blank gives a nonempty forest component, counting isolated blank vertices. In the absence of blanks the assumption of no proper colouring applies. Subtract (3) in expectation. By (1),
$$
 \sum_v b_vd_v\le(2m/n)(\alpha s+\beta j)+
     \sqrt{2H(\alpha^2s+\beta^2 j)}.
$$
For positive $c=C-2mB\alpha/n$ and $e_0=E-13B-2mB\beta/n$ put
$$
 \Gamma=\frac{B^2}2\max(\alpha^2/c,\beta^2/e_0).
$$
The two terms $-cs-e_0 j$ together with the square-root term multiplied by $B$ have sum at most $\Gamma H$, by completing a square in $\sqrt{cs+e_0j}$. The empty forest is also available. Consequently
$$
 1\le nq+m(p_\tau-B)+\min(mB,\Gamma H). \tag{6}
$$

## Exact computation

[The driver](checks/points.py) and [the quadrature](checks/tilt.cpp) use integer arithmetic. Here are details for reproducing the bounds.

* For the holes, $q$ comes from trapezoids. The overlap area at displacement $(x,y)$ with nonnegative components is the integral of the positive part of $\min(2a,2b,a+b-x)$ for $a=\ell(t), b=\ell(t-y)$ on the common height range of the two holes. Between consecutive knots of either profile the minimum is concave. Use its chord with endpoint values rounded down and integrate the positive part of this linear lower bound. Round displacements up in units $10^{-12}$. For $g$ take right endpoints of 16,384 equal subintervals of $[0,h]$. For parent edges partition $s=\tan(\theta/2)$ into 8,192 equal intervals on $[0,1]$. Use the larger coordinate displacements at the two respective ends and the lower angular density $2/(1+s^2)$ at the right end. The computation uses $3.14159<\pi<355/113$.
* For each $\tau=0,.01,\ldots,.25$ the quadrature uses a rectangular grid of steps $.0001$ in $y$ and $.00002$ in $t$, aligned with the hole knots. At the nodes write $\rho=(Q(u)+2w-Q(v'))/2$, using the integer floors of the two roots at scale $10^{12}$ and rounding down in these units. Allow thresholds from $\max(.867,\rho-.008)$ through $\min(.979,\rho+.008)$. Interpolate thresholds linearly between heights. The program checks the stated ranges and the upper-end test at $t=.08$, allowing the error below.
* On this rectangle $0\le z\le.58$, so $|Q''|<2$ and $|(1/Q)'|<1.1$. Each length before truncation is bounded above by the bilinear interpolant of its nodal values enlarged by $3\cdot10^{-9}$, since $2(.0001^2+.00002^2)/8$ is smaller. Allow two extra units of $10^{-12}$ for the root and hole floors. Taking positive parts at the nodes preserves the upper bound by convexity. At each node use an upper bound on $1/Q$ enlarged by $.0002$ to cover its change anywhere in an adjacent cell. These factors are positive even after subtracting $\tau$. Hence the tensor trapezoid sum of the resulting products is an upper bound. In particular no assumption about which branch is active inside a cell is necessary.
* The sum separates over heights. At one height and one sign it is a positive weighted sum of positive parts of affine functions of $r$. The minimum on its allowed interval occurs at an endpoint or a breakpoint. The program sweeps these sorted breaks, updating the affine expression. It uses the same sweep for all tested tilts. Its output is the sum of the two signs' integrals with denominator $2\cdot10^{35}$. Root products and quadrature accumulations use signed 128-bit integers. There are at most 20,005 terms per height with weights below $3\cdot10^{12}$ before the factor 100. Each breakpoint has absolute value below $3\cdot10^{12}$. Including the factor 100, both signs and the outer weights, a conservative bound on the final sum is $20005(4\cdot10^{12})^2\cdot100\cdot1251\cdot4<2\cdot10^{35}<2^{127}$. The common denominator also fits. The unscaled sums of slopes fit in 64 bits.
* The driver groups consecutive edge counts into intervals $[m_0,m_1]$ of 24 integers starting at 315529 and stops when $V(m_0)<0$. The function $V$ decreases. Put $v_0=V(m_0)$ and split $[0,v_0]$ for $L$ into 64 equal closed intervals. Use their left ends for an upper bound on $H$ and their right ends for an upper bound on $f$. These bounds on $f$ are below $1/2$. Use $m_0$ in (2), rounding the lower bound down to the tilt grid, with zero always available. Use $m_1$ in (6) and in $\Gamma$, since the two denominators remain positive and $p_\tau>B$ for the certified upper bounds. This checks 133,184 boxes. The [maximum upper bound](checks/points.json) on the right of (6) is $0.999794582417356340$, strictly below one.

This contradiction proves the theorem. It uses the cited crossing inequality. No finite graph demanding seven colours is produced by the proof.
