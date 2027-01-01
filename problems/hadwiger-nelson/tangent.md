# The exceptional separation one in the stability theorem

**Proposition.** The [stability theorem](collars.md) also holds at $d=1$. In particular two unpinched centres for the same triple cannot have separation anywhere in $(d_0,\sqrt7)$.

All perturbations below can be assumed smooth. If three-colourable open neighbourhoods existed for a sequence of $C^1$ perturbations tending to the exact circles, smoothing each parametrization sufficiently slightly would keep its image inside the corresponding open neighbourhood. Further, we may translate the second curve arbitrarily slightly to make the cross-contact equation regular. Indeed the equation
$$
 |x(s)-y(t)-v|^2=1
$$
in the joint variables has nonzero derivative in $v$ on its level set. Sard's theorem applied to projection of that level set onto the translation plane gives regularity in $(s,t)$ for almost every $v$. All uses of closeness are uniform as the two parametrizations tend to the original ones. As in the stability theorem, work with the continuous map into the circle of circumference three on both curves. The increments of the lifts under the actual forward unit chord maps are in single intervals and the forward and backward maps are uniformly close to angular translation by $\pm k$, with $k=60^\circ$.

## Resolving the three crossings

For the unperturbed facing parameters $x(s)=(\cos s,\sin s)$ and $y(t)=(1-\cos t,\sin t)$, the equation $|x(s)-y(t)|^2-1=0$ factors as
$$
 -8\sin(s/2)\sin(t/2)\cos((s+t)/2)=0.
$$
Only the zero set will matter. On the angular torus it consists of
$$
 V:\ s=0,\qquad H:\ t=0,\qquad D:\ s+t=180^\circ\bmod360^\circ .
$$
The three pairwise crossings are distinct. Use subscripts $+$ for the arcs in the nonnegative principal quadrant, and $-$ for the corresponding arcs in the nonpositive quadrant. For example $D_+$ goes between $(0,180^\circ)$ and $(180^\circ,0)$. The six arcs persist outside small disjoint disks about the crossings, by the implicit function theorem on compact regular subarcs. Each disk has four boundary contacts, still transverse for small perturbations. Because the perturbed zero set is a smooth one-dimensional manifold, inside a disk its four ends must be paired by disjoint arcs, possibly with additional closed components. Opposite ends cannot be paired as that would give intersecting arcs in the disk.

Take real lifts $A(s),B(t)$ of the triangle map in these original parameter orientations. Write $[L,L+1]$, $L=3n+1\ge1$, for the increment range on the first curve, after orienting the target. At the two intersections near $(k,k)$ and $(-k,-k)$ choose the lift normalization
$$
 A(s_+)-B(t_+)=0,\qquad A(s_-)-B(t_-)=-3J,\qquad J\in\mathbb Z.
$$
These intersections of the plane curves are transverse. They are not contacts. A preceding or following neighbour of an intersection point on either curve is, however, at unit distance from that same point viewed on the other curve.

Put $P=[L,L+1]$. In principal charts outside the crossing disks, the differences $A(s)-B(t)$ belong to the following intervals.

| Arc | Difference |
|---|---|
| $D_+$ | $P$ |
| $V_+,H_+$ | $-P$ |
| $D_-$ | $-3J-P$ |
| $V_-,H_-$ | $-3J+P$ |

To check the signs, on $D_+$ first use the forward neighbour on the first curve of the upper intersection at a contact close to $(2k,k)$. Then use the forward neighbour on the second curve at a contact close to $(k,2k)$. Since the lift differences on that component lie in one interval of length one of the form $[1+3z,2+3z]$, this also proves that the forward increments of $B$ lie in $-P$. The backward neighbours give the two other positive-quadrant entries. At the lower intersection use the backward neighbours on $D_-$ and the forward ones on $V_-,H_-$. The disks can be taken small enough that all these test contacts lie on the regular subarcs.

Write the period changes of $A,B$ as $3m_A,-3m_B$. At the crossing $(0,180^\circ)$, use the chart with $t$ close to $180^\circ$ on both sides. The two negative-quadrant entries of the table acquire $+3m_B$ in their difference. The arcs $D_+,V_+$ cannot be paired since $P$ and $-P$ are different allowed intervals. Nor can an arc be paired to its opposite continuation. Thus $V_+$ connects to $D_-$ and $D_+$ to $V_-$. The two intervals on either such pair must agree, so $J=m_B$. At $(180^\circ,0)$ the same argument adds $+3m_A$ on the other side, giving $J=m_A$. Put $m=J$. No choice at the third crossing is needed.

## Two walks on the regular parts

Use the two lifts
$$
 F_0(r)=A(r)+3m/2,\qquad F_1(r)=B(-r).
$$
Each forward chord gains between $L$ and $L+1$ in the respective lift.

For $r$ in any compact subinterval of $(-180^\circ,0)$ a contact from one curve to the other ends at parameter $o(1)$ on the other sheet, with gain in $3m/2-P$. Indeed from sheet 0 take $H_-$ and from sheet 1 take $V_+$. The contact parameters are uniformly close to their original values on the stated compact intervals.

If $m\ge 2L+1$, take such a contact and then one backward chord. From a small fixed interval about $-k$ this always lands back inside that interval for sufficiently small perturbations. The gain is at least $3m/2-2(L+1)\ge L-1/2>0$. Infinite iteration is impossible.

For $r$ in a compact subinterval of $(0,180^\circ)$ a contact to the other sheet ends at $r+180^\circ+o(1)$ with the same gain range $3m/2-P$. From sheet 0 use $D_+$ with the argument of $B$ decreased by a full turn. From sheet 1 use $D_-$ with the argument of $A$ increased by a full turn. These contact maps have derivatives close to one on compact subintervals, so they can be traversed backwards. By subtracting a full turn from both endpoints, each $r\in[-140^\circ,-40^\circ]$ has a reverse move to parameter $r-180^\circ+o(1)$ with gain at least $L-3m/2$.

If $m\le2L$, follow that reverse move by two forward chords. This gains at least $3L-3m/2\ge0$ while decreasing the argument by $60^\circ+o(1)$. As soon as the argument falls below $-140^\circ$ take additional forward chords until it returns to the interval. A forward chord cannot overshoot the $100^\circ$-wide interval. All arguments remain bounded, but the extra chords occur infinitely often and each gains at least $L$. Again this is impossible.

Both cases contradict boundedness on compact intervals. This proves the proposition, without assuming a common bound on the variation or degree of the lifts for different perturbations.
