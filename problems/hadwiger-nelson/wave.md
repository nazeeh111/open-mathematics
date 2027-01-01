# How far can the six-colour wave be improved?

The starting point is the six-colour wave of [O'Neill, Kirkby, Astra and Fable, §§2–3](https://github.com/charlieoneill11/maths-releases/blob/df499d7f102b99d02b0d596fc01eeff966f0b902/hadwiger-nelson/paper/main.tex), itself based on Parts's lattice. We retain the row labels but permit arbitrary interleaving, independently at every point in broad vertical bands. We obtain a lower bound by averaging the **amount** assigned at each height. The same calculation gives a nearly optimal explicit construction and an obstruction even to nonmeasurable choices in these bands.

## Result

Fix a half-width $9/10\le w\le 1$ and let $H=1/2$. Use six labels $A_0,A_1,A_2,B_0,B_1,B_2$, with subscripts taken modulo three. For each pair of integers $i,k$ put down the following two rectangles, called slots. The coordinates in each row of the table refer to the point $(u,y)$ of the plane.

| Slot | Local horizontal coordinate $v$ | Local height $t$ | Label |
|---|---|---|---|
| $A(i,k)$ | $u-2wi$ | $y-3i/4-kH$ | $A_k$ |
| $B(i,k)$ | $2w(i+1)-u$ | $y-3i/4-kH+1/4$ | $B_k$ |

The slot consists of the points $-h\le v\le w+h,\ 0\le t\le H$, where
$$
 0.1\le h\le \min(\sqrt3/4,\ w-\sqrt{15}/8).
$$
For example one may take $h=0.4$ at every width. The condition $h<w/2$ follows from these bounds. Between the vertical bands each point has a prescribed label. In each band of width $2h$, either of the two incident labels may be chosen. At a row boundary any incident slot containing the point is allowed. No regularity or consistency between different choices is imposed.

For a measurable choice $c$ define the fraction of monochromatic unit segments by
$$
 p(c)=\liminf_{R\to\infty}\frac{1}{|Q_R|}
 \int_{Q_R}\int_{S^1}1_{\{c(z)=c(z+e)\}}\,d\sigma(e)\,dz ,
 \qquad Q_R=[-R,R]^2,
$$
where $\sigma$ is uniform probability. The following bounds are uniform over the stated widths and band sizes, with the infimum over all those parameters and all measurable choices.
$$
 \boxed{4.0771451703\cdot 10^{-6}<\inf p(c)<4.0771451705\cdot 10^{-6}.} \tag{1}
$$

**No arbitrary proper six-colouring can obey the slot restrictions everywhere.** The same holds on every sufficiently large square, with no fixed pattern of choices required from one square to another. We explain this consequence separately below.

A pointwise limit of these constructions cannot give a proper colouring either, even with aperiodic choices in the bands. Indeed for a fixed coordinate frame the allowed parameter range is compact. Take a convergent subnet of the parameters. At each fixed point only finitely many slots are possible and each membership condition is closed, so the limit still obeys the lists. The arbitrary-colouring obstruction applies. The largest edge count at which the *unrepaired* first-moment argument $m p<1$ can succeed in this class is exactly $245269$. The stronger published guarantee for $245510$ edges uses a repair and is unaffected. There is no claim here about unrestricted colourings having a positive monochromatic fraction.

## From arbitrary choices to two wall positions

Up to a null set each point belongs to one or two slots, with different labels in the latter case. Record which slot is chosen. For a fixed slot and height $t$, the set $M$ of chosen horizontal coordinates contains $[h,w-h]$ up to endpoints and is contained in $[-h,w+h]$. Define
$$
 L=h-|M\cap[-h,h]|,\qquad R=w-h+|M\cap[w-h,w+h]|.
$$
Here bars denote length. These values lie in $[-h,h]$ and $[w-h,w+h]$ respectively. All slice computations are for almost every height.

If two such slices $M,N$ are compared with a horizontal shift $D\ge2h$, then
$$
 |\{v\in M:v+D\in N\}|\ \ge\ [R_N-L_M-D]_+. \tag{2}
$$
Indeed only $[-h,w+h-D]$ can contribute. If this interval is nonempty, at most $L_M+h$ is missing on the left and $w+h-R_N$ on the shifted right, since the interval ends at or before $w-h$ and its translate starts at or after $h$. If empty the bound is zero. For actual intervals $M=[L_M,R_M],N=[L_N,R_N]$ equality holds. Inequality (2) is useful because the positive part is convex.

Average the functions $L,R$ over the slots within $Q_R$ (here the subscript on the square is the ambient size), both families with equal weight, and over replacing $t$ by $H-t$. Denote these averages by $\bar L(t),\bar R(t)$. One may use all slots completely inside the square at distance at least two from its boundary. For each family the count is $|Q_R|/(2wH)+O(R)$. In any such average, reindexing by a bounded change of the two indices in a bijective matching changes it by $O(1/R)$ uniformly in the height. Indeed the unmatched slots lie in a strip of bounded width about the square boundary, with $O(R)$ possible indices. All constants can be taken uniform over the allowed widths.

At the left band of $A(i,k)$ the other slot is $B(i-1,k+2)$ with the same height and opposite horizontal coordinate. Their two $L$ values sum to zero. At the right band the other slot is $B(i,k')$ with $k'=k$ or $k+1$ and height $t+H/2$ modulo $H$. Their $R$ values sum to $2w$. The reflection in height commutes with this half-period change. Thus
$$
 \bar L(t)=O(1/R),\qquad \bar R(t)+\bar R(t+H/2)=2w+O(1/R).
$$
Use periodic extension in height. Replace $\bar L$ by zero and $\bar R(t)$ by
$$
 r(t)=\tfrac12(\bar R(t)+2w-\bar R(t+H/2)).
$$
The cost is $O(1/R)$ in each comparison (2). We have $r(H-t)=r(t)$ and $r(t)+r(t+H/2)=2w$ almost everywhere. These means may depend on the square. No passage to a limiting profile is needed.

## Counting contacts

Work in radians. Put $\phi(t)=\arcsin t$ for $0\le t\le1$. Define the nonnegative functions
$$
 A(t,r)=\int_0^{\phi(t)}[r-\cos\theta]_+\,d\theta,\qquad
 B(t,r)=\int_{\phi(t)}^{\phi(3/4)}[\cos\theta-r]_+\,d\theta
$$
on the ranges used below, where $t\le3/4$.

We count a subset of the monochromatic contacts. For each slot take the unit displacement with positive horizontal coordinate in its local frame and vertical component either $+\sin\theta$ or $-\sin\theta$, $0<\theta<\pi/2$. Include the reverse ordered segments too. These are disjoint counts except on null sets because each endpoint has a unique chosen slot and the two slots compared are always from the same family. In each case apply (2) and then Jensen's inequality in the average over slots and signs.

* For contacts in the same slot, a positive vertical step ending at $t$ requires $\sin\theta\le t$. The shift $D=\cos\theta\ge\sqrt3/2\ge 2h$. The bound is $[R(t)-L(t-\sin\theta)-D]_+$. A negative step gives the reflected heights. The mean therefore contributes $A(t,r(t))$, up to the boundary error.
* For contacts in the next column of the same family, take the copy of the same label higher by $3/4$ for a positive vertical step. This is $A(i+1,k)$ or $B(i-1,k+3)$. For a negative vertical step take the copy lower by $3/4$, namely $A(i+1,k-3)$ or $B(i-1,k)$. Count only $\sin\theta\le 3/4$. With positive step and starting height $t$, the new local height is $t-3/4+\sin\theta$, requiring $\sin\theta\ge 3/4-t$. The horizontal coordinate goes *back* by $D'=2w-\cos\theta\ge2w-\sqrt{15}/4\ge2h$, since $\sin\theta\ge1/4$. The bound is $[R(t)-L_{\rm next}(t-3/4+\sin\theta)-D']_+$. The other sign again gives reflected heights, and the reindexed $L$ average has the same boundary error. This contributes $B(3/4-t,2w-r(t))$.

For the count one may keep only starting slots two units inside the boundary. Their endpoints and the reverses are then counted inside the square. The total slot density $1/(wH)$, the two signs, the reversal and the angular normalization $1/(2\pi)$ give a factor $4/(\pi w)$. Thus the normalized bad fraction on the square is bounded below, up to $O(1/R)$, by
$$
 \frac{4}{\pi w}\int_0^H (A(t,r(t))+B(3/4-t,2w-r(t)))\,dt. \tag{3}
$$
This finite-square argument works also for choices made only on the square, counting just pairs with both endpoints inside.

For the upper example, use the same interval $[0,r(t)]$ in every slot, reflecting as prescribed by each slot's coordinates. The two profile identities make the intervals fit across both types of bands. Take any admissible tie convention on boundaries. If $0.86<r(t)<0.99$ almost everywhere, (3) equals the limiting bad fraction. To see completeness of the count, same-column copies of the same label differing by three or more rows have vertical gap at least one. Columns more than one step apart have horizontal gap greater than one. For the adjacent columns the vertical offsets are congruent to $3/4$ modulo $3/2$, so only $\pm3/4$ can contribute. A vertical component of magnitude at least $3/4$ gives horizontal magnitude at most $\sqrt7/4$, smaller than $2w-\max r$. Here and below an essential upper bound may replace the maximum. Equality in (2) and the common profile now give equality in (3).

## A bound independent of the profile

For $1/4\le t\le3/8$ put $z=3/4-t$, $r=r(t)$ and $s=2w-r=r(z)$. Grouping the four heights $t,z,H-t,H-z$, the integrand for their combined contribution to (3) is
$$
 G(t,r)+G(z,s),\qquad
 G(u,v)=A(u,v)+B(u,v)+A(H-u,v)+B(1-u,v).
$$
For any angle $0\le a\le\phi(3/4)$,
$$
 A(u,v)+B(u,v)\ge v(\phi(u)-a)+\sin a-u.
$$
Indeed integrate $v-\cos\theta$ from $a$ to $\phi(u)$, using the reverse orientation when necessary. Equality holds for $v=\cos a$. When $a\le \phi(H-u)$ we may add the lower bound $v(\phi(H-u)-a)+\sin a-(H-u)$ for the third term.

The [certificate](checks/wall.json) specifies a piecewise affine function $\lambda(t)$ by integer values divided by the stated scale, uniformly spaced on each of the intervals either side of the stated split. Either value at the split suffices for integration. Write $j=1$ on the first interval and $j=0$ on the second. Use
$$
 a=\frac{\phi(t)+j\phi(H-t)-\lambda(t)}{1+j},\qquad
 b=\phi(z)-\lambda(t).
$$
The checker ensures $a\le\phi(H-t)$ on the first interval and $a\ge\phi(H-t)$ on the second. Apply the extra term just when $j=1$, and use $b$ for $z$ without that extra term. Both linear coefficients are then $\lambda(t)$. Thus
$$
 G(t,r)+G(z,s)\ \ge\ 2w\lambda(t)+I(t),\qquad
 I(t)=(1+j)\sin a+\sin b-\tfrac34-j(H-t). \tag{4}
$$
In particular the lower bound has **no dependence on the interleaving**. The numerical search found the slopes by approximately solving $\cos a+\cos b=2w$ and adjusting the mean to bring the integral of $I$ close to zero. Only the certified inequalities matter.

## A matching example and rigorous errors

Take $X=0.92367769168885$ for $w$, $h=0.4$, and put $r(t)=\cos a,\ r(z)=2X-\cos a$ on this pair of intervals. Reflect for the two other heights. At shared endpoints choose values respecting the two identities, in particular $r(3/8)=X$. These are Borel choices and the fits across the seams are exact. The data permit direct evaluation of all the angles by the displayed formulas.

Here are details of [the independent integer checker](checks/wave.py), which uses only elementary interval operations from [compass.py](checks/compass.py). The mesh on each interval is at most $1/15000$, $|\lambda|<0.03$, and all slopes lie in $[-2,0]$. Hence both angles are positive and below $\phi(3/4)$. The comparison to $\phi(H-t)$ follows from the knot comparisons because $\phi(t)-\phi(H-t)$ increases and $\lambda$ is nonincreasing on each interval. The sine and cosine values change by at most $4/15000$ from a knot. The knot comparisons therefore give
$$
 .899<\cos a<.981,\quad .869<\cos b<.941,\quad .299<\sin b<.491 .
$$
Also $\sin a<.5$ by the cosine bound. At $v=\cos a$ we thus have equality in the first contribution to (4), including the two dropped or included extra terms, since $1-t\ge5/8$. At $v=\cos b$ both extra terms for $z$ vanish since $H-z\le1/8$ and $1-z\ge1/2$.

On a mesh cell of length $l$ the defect $D=2X-\cos a-\cos b$ has $|D''|\le24$. In fact the absolute first derivatives of $a,b$ are below $3.2$ and their absolute second derivatives below $1$. Linear interpolation therefore bounds $|D|$ by the maximum at the two endpoints plus $3l^2$. Call the largest such bound $E$. The checker gives $E<2\cdot10^{-8}$. Thus $s=\cos b+D$ satisfies $.869-2\cdot10^{-8}<s<.95$. In particular $s>\sqrt3/2$ and $s<\sqrt{1-(1/8)^2}$, so both extra terms still vanish. In this interval the second derivative in $v$ of $A(z,v)+B(z,v)$ is $1/\sqrt{1-v^2}<4$. The tangent at $\cos b$ gives an error at most $2E^2$ pointwise. This proves an upper bound for the constructed wave from the very same integrals.

Write $M=\int_{1/4}^{3/8}\lambda$ and let $[L,U]$ enclose $\int_{1/4}^{3/8}I$. Integrate $\lambda$ exactly. For $I$, use one Simpson panel per mesh cell with error at most $1500l^5/2880$. Indeed on the argument interval $[0,1/2]$ the first four derivatives of arcsine have absolute bounds $1.2,1,4,20$. Thus the fourth derivative of either sine is bounded by $4^4+6\cdot4^2+3+4\cdot4\cdot4+20<500$ by the chain rule. The quadrature is separate on the two sides of the split. All sine and cosine samples use addition and half-angle formulas, integer square roots and the Taylor series for $\sin\lambda,\cos\lambda$ through degrees $17,16$ respectively. The first omitted absolute terms are below $10^{-41}$. Machin's identity with alternating arctangent bounds encloses $\pi$. No floating-point output of [the generator](search/wave.py) is a proof input except as proposed rational data to be checked.

All together,
$$
 \frac4\pi\left(2M+\min(L,10L/9)\right)
 \ \le\ \inf p(c)\ \le\
 \frac4\pi\left(2M+\frac{U+2E^2/8}{X}\right).
$$
The minimum accounts for the sign of the small intercept and the whole allowed range of $w$. The [enclosures](checks/wave.json) imply (1) and the claimed first-moment threshold.

## Unrestricted choices inside the bands

Suppose some arbitrary proper colouring obeys the restrictions on an arbitrarily large square. Apply the [tagged transfer](rings.md) on its interior, imposing the slot lists as well. Each label is allowed on a locally finite union of closed rectangles. A forbidden tag is an open condition in the interior, and its indicator is on the continuous factor because it depends only on the torus coordinate. Project the corresponding root-indicator inequality, exactly as in [the fourfold-point argument](multiplicity.md). The transferred measurable colouring therefore respects the slots almost everywhere and has zero bad fraction on internal segments. Changing the negligible set of exceptions to admissible choices does not affect that fraction. This contradicts the uniform finite-square lower bound.

For a measurable proper colouring of the whole plane, even violating the lists rarely is insufficient. Change every violation to an admissible choice. Each new bad segment has at least one changed endpoint. By translation invariance and the $O(R)$ boundary area, the lower asymptotic fraction of violations in squares is at least half the lower bound in (1).
