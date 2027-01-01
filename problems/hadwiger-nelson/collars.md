# From exact circles to one-sided colour regions

Throughout this note the separation $d$ is fixed. Write $d_0$ for the [left endpoint](small.md). A curve is close to a unit circle when its parametrization and first derivatives are uniformly close to the standard ones. No bound on a colour boundary's derivative is assumed.

**Stability theorem.** Let $d_0<d<\sqrt7$ and $d\ne1$. Two simple closed curves sufficiently $C^1$-close to the two unit circles with centres at distance $d$ cannot have a common three-colourable open neighbourhood.

This goes beyond an obstruction on open neighbourhoods of the original circles. The two perturbed curves need not include any of the original points. Their neighbourhoods may be arbitrarily thin compared to the size of the perturbations. We use only the [continuous map with separation one](interval.md). A weak measurable colouring on a neighbourhood would suffice for the same contradiction.

## Useful facts about perturbations

Use the parametrizations $x(s),y(t)$ of [the two circles](bicycle.md) with angles in degrees and $k=60^\circ$. For each curve the map taking an argument to the next unit chord endpoint is a periodic lift $P(s)$ close in $C^1$ to $s+k$. The preceding endpoint map is the inverse and is close to $s-k$. This follows by the implicit function theorem since the derivative in the second argument of the squared distance at the two solutions is nonzero. Outside small tubes about those solutions the distance has a uniform gap from one by compactness. Thus no new solutions appear. Every point of the two curves is visible.

The level set of cross contacts on the angular torus is regular for the unperturbed curves. Otherwise the unit chord would be perpendicular to both tangents, giving collinear centres and endpoints and $d=1$ or $3$. The whole level set of the perturbed curves is close to it and homeomorphic to it. Indeed in a tubular neighbourhood of the original compact level set, use normal coordinates. The derivative of the defining function along the normal is bounded away from zero in a sufficiently small tube. Each short normal segment still has a unique zero by the intermediate value theorem and strict monotonicity, and on the compact remainder there is no zero. In particular connectedness persists. Projections converge in Hausdorff distance.

Use a real lift $A$ or $B$ of the colour map along each real parameter line. The increment under $P$ belongs to one interval $[3n+1,3n+2]$ throughout, for some integer $n$ for each curve. We can orient the target to make this increment positive for $A$. Lifts and degrees may depend on the perturbations. We use no uniform bound on their oscillation.

## Intersecting curves with $1<d<2$

The cross contacts remain connected in a proper angular chart on each circle, with each chart avoiding the outward point at $180^\circ$. The two curves still intersect transversely near the upper intersection. At such an intersection match the two lifts. Both its preceding and its following unit neighbour on the first curve are in the chosen chart, with the intervening arc through the intersection. This holds since the original three angles are $\arccos(d/2)$ and its shifts by $\pm k$, all strictly between $-180^\circ$ and $180^\circ$. The two cross differences at these contacts differ by at least two, summing two successive positive increments of $A$. Connectedness requires them to lie in one interval of length one. This is impossible.

## The regime $2\le d<\sqrt7$

Use $\phi,\eta,g,h$ as in [the right-hand calculation](bicycle.md). In the principal chart the contact projection is $[-\phi,\phi]$. Its two branches have second parameters $g\le h$, agreeing at the endpoints. We record the geometric inequalities
$$
 k-\phi>-\eta,\qquad \phi+\eta>k,\qquad
 g(s)\le\eta\le h(s)\quad(-\eta\le s\le\phi).
$$
The first two follow from $\cos(\phi-\eta)=(5d^2-9)/(4d^2)$ and $\cos(\phi+\eta)=(d^2-5)/4$. For the last one, the only contacts at level $\eta$ have first parameters $-\eta,\phi$. Indeed $(\phi,\eta)$ is the tangency and $(-\eta,\eta)$ is a contact by $d^2+4-4d\cos\eta=1$. Thus $g(-\eta)=-\phi$, $h(-\eta)=\eta$ and at $s=\phi$ both branches equal $\eta$. In the interior $h$ exceeds $\eta$, as seen at $s=0$. By reflection the reversed inequalities apply to the other side. The branch separation $h(t)-g(t)$ decreases with $|t|$ and equals $\phi+\eta$ at $|t|=\eta$.

On the perturbed contacts $A(s)-B(t)$ lies in one interval of length one. Add a constant to $B$ so its difference from $A$ on contacts has absolute value at most $1/2$. This adjustment is only for comparing lifts. Orient the parameter of each curve in the direction of its positive increments, retaining or negating $t$ on the second. Choose an interval $[L,U]$ with
$$
 -\eta<L<k-\phi,\qquad k-\eta<U<\phi
$$
and choose $\delta>0$ with $U-\delta>k-\eta$. Both parameters are now measured in their own increasing orientations. Choose a maximizer over the two adjusted lifts on this same interval, breaking ties by the smallest parameter. The following moves give a contradiction. We describe them first on the original curves. Every move has a strict geometric margin, so the same moves exist on sufficiently close perturbations.

* With opposite orientations, take a cross contact to the other curve at oriented parameter $t=-h(s)$, and then take the forward chord on that curve. The result belongs to $[k-\phi,k-\eta]\subset(L,U)$ and gains at least $1/2$. The same formula works from either curve by exchange and simultaneous reflection before negating one parameter.
* With matching orientations take the cross contact to $t=g(s)$. If $t+k\le U-\delta$, take the forward chord on the other curve, again gaining at least $1/2$.
* Otherwise $-\eta<U-\delta-k<t\le\eta$. Take the second cross contact back to the first curve at $g(t)$ and then its forward chord. Since $h(t)-g(t)\ge\phi+\eta>k$ and $h(t)\le\phi$, we have $g(t)\le-\eta<s$, hence $s=h(t)$. The final parameter $g(t)+k$ is at least $k-\phi>L$ and smaller than $s$ by at least $\phi+\eta-k>0$. The net gain is at least zero. This contradicts the choice of the smallest maximizing parameter.

All selected cross branches are evaluated on compact subintervals of $(-\phi,\phi)$, including the second contact in the last case. Thus they persist with uniformly small errors by the implicit function theorem. Classify the move using the **original** parameter formulas at the maximizing parameter of the perturbed problem. The margins just established keep all landing points in the interval and preserve the strict decrease of the last move. The gains come from exact contacts, so have no error.

## The regime $d_0<d<1$

Use the notation $g,h,H,a,\gamma$ of [the left-hand proof](small.md). The two cross branches persist as decreasing diffeomorphisms on the parameter lines, since both projections were nonsingular. Denote the perturbed branches by $g',h'$ (primes here mean perturbed maps, not derivatives). Their displacements relative to the original branches tend to zero uniformly. The lifts along the two curves have opposite degrees $m,-m$ since $A(s)-B(g'(s))$ remains in a bounded interval.

At the intersection near the upper crossing match the lifts. The contact from that point to the preceding neighbour on the other curve belongs to the lower branch, by the strict branch separation at the limit. Similarly the following neighbour uses the upper branch. Let $L=3n+1$ be the lower endpoint of the positive increment interval for $A$. Then
$$
 -L-1\le A(s)-B(g'(s))\le -L,\qquad
 L\le A(s)-B(h'(s))\le L+1.
$$
Indeed use first the preceding and following neighbours on the first curve while at the intersection on the second. The contacts lie on the claimed branches by convergence to the original contacts. Then using the neighbours on the second curve shows its own forward increment in its original parameter is in $[-L-1,-L]$ throughout.

Use the two oriented lifts $A(s)+3m/2$ and $B(-s)$. On either curve a forward chord advances the argument by $k+o(1)$ and increases the lift by $[L,L+1]$. There are also forward cross contacts from each curve to the other at arguments uniformly close to $H(s)$, with increment in
$$
 [3m/2-L-1,3m/2-L].
$$
From the first curve use argument $360^\circ-h'(s)$ on the second, and from the second use $(g')^{-1}(-s)$ on the first. The period change of $B$ gives exactly the displayed bounds. These increasing lifts of the contact maps have inverses uniformly close to $H^{-1}$.

### Degrees outside the middle value

We first force $m=2L+1$, even though the original full circles may be absent. By the contact test at angle sum $120^\circ$,
$$
 H(s)>s+2k \quad\Longleftrightarrow\quad
 \cos(s+k)<d/2 .
$$
This follows by substituting the candidate second angle $s+2k$ at the first argument $-s$. The reverse strict inequality occurs for $\cos(s+k)>d/2$. Both open angular regions contain an interval longer than $k$. The corresponding inequality $H^{-1}(s)<s-2k$ holds on the first interval translated by $2k$.

* If $m\le2L$, take a backward cross contact followed by two forward chords. The gain is at least $2L-(3m/2-L)\ge0$. On a closed interval longer than $k$ chosen inside the inverse inequality this decreases the argument by a fixed positive amount.
* If $m\ge2L+2$, take a forward cross contact followed by two backward chords. The gain is at least $3m/2-L-1-2(L+1)\ge0$. Choose the closed interval inside $H(s)<s+2k$, again obtaining a fixed decrease.

All these strict decreases survive small perturbations. Starting in the chosen interval, take the move whenever in the interval. Whenever below it, use forward chords until back in the interval. The last such step cannot overshoot the interval since its length exceeds $k$ with slack. All visited arguments stay bounded, because each move has bounded displacement. Infinitely many returning chords are necessary, and every one gains at least $L>0$. This contradicts boundedness of the two lifts on a compact parameter interval.

### The middle degree

Now $m=2L+1$ and one forward cross contact followed by a backward chord gains at least $L-1/2$. Its angular map on both sheets is uniformly close to $H(s)-k$. If $d>\sqrt3-1$, this limiting map takes $[-\gamma,0]$ across a fixed point in the repelling direction. Use instead $[-180^\circ,-\gamma]$. At its left endpoint $H(s)-s>k$ since $g(180^\circ)=-\arccos((1+d)/2)=-\gamma$. At its right endpoint $H(s)-s=2\gamma<k$. Thus each increasing perturbed map takes this compact interval into itself. The positive gain is impossible.

For $d_0<d\le\sqrt3-1$, use the increasing $k$-periodic lift $T$ in [the return-map argument](small.md). Its proof of $T^4(s)\le s+k-\delta$ for some $\delta>0$ remains valid at $d=\sqrt3-1$. There the lower bound on the single-step increment is non-strict, which is immaterial for the fourfold comparison. On $I=[-k-a,-a]$ the move just described is uniformly close to $T$. When it lands above $-a$, take one additional backward chord. For all sufficiently small perturbations the reduced walk stays in $[-k-a-\rho,-a]$ with $\rho$ tending to zero. Indeed before reduction the original range on $I$ is $[-k+a,a]$ with strict slack at both $-k-a$ and $k-a$. This persists on a slightly enlarged interval. At a reduction the undershoot below $-k-a$ is at most the uniform error in a backward chord from a step of $-k$.

Unfold by adding $k$ times the accumulated number of reductions to each reduced argument. By periodicity the unfolded step differs from $T$ by $o(1)$ uniformly, including the narrow extra interval just described by continuity at the seam. Uniform continuity of $T$ makes each four-step increase at most $k-\delta/2$ for all sufficiently small perturbations. So in $4N$ steps there are at most $N(1-\delta/(2k))+2$ reductions. The net gain is at least
$$
 4N(L-1/2)-(L+1)(N(1-\delta/(2k))+2),
$$
unbounded even for $L=1$. This proves stability.

## Application to six colours

Use the [dense open reduction](regular.md), denoting the six closed supports by $C_i$. Call $x$ a centre for a triple $I$ if for every pair $i,j\in I$ there is a nontrivial connected compact set $K_{ij}\subset C_i\cap C_j$ containing $x$. For each unit direction $e$ consider the three sets of values
$$
 \{\,|x+e-z|-1:z\in K_{ij}\,\}.
$$
If two contain positive values then some inner collar of the circle near $x+e$ misses all three closed supports by straddling. If two contain negative values the same holds on the outside. Call the centre unpinched when at least one alternative holds in each direction. Failure requires some $K_{ij}$ to lie entirely on a unit circle centred at $x+e$. There are at most three such directions since two distinct unit circles meet in at most two points and each continuum has infinitely many points.

At an unpinched centre let $O$ be the open complement of the three closed supports. The unit circle has arbitrarily close smooth radial perturbations contained in $O$. Indeed cover the angular circle by finitely many arcs with uniform inner or outer collars as above. Take a smooth partition of unity subordinate to these arcs and average signs $-1$ for inner and $+1$ for outer. Add a small positive multiple of the result to radius one. If the result vanishes, both collars are present locally and every missing point on the intervening unit arc also lies in $O$. Otherwise an open patch of one of the three labels would approach such a point without entering either open collar, which is impossible. The perturbed curves converge in $C^1$.

The complete colouring given by the dense open reduction uses only the three complementary labels on $O$. Consequently two unpinched centres for the same triple cannot have separation in $(d_0,1)\cup(1,\sqrt7)$. Two unpinched centres for disjoint triples cannot have separation in $(0,2)$ either. Their curves intersect by transversality while the two allowed open sets are disjoint. This leaves the possibility of pinches, centres without the required continua, and the exact separation one in the same-triple case.
