# A fourfold point forces an arc missing both outside colours

As in [the open-patch reduction](regular.md), let six pairwise disjoint open sets $U_i$ have dense union in the plane and no internal unit pair. Put $C_i=\overline{U_i}$ and $S(z)=\{i:z\in C_i\}$. Write $\omega_z=z+S^1$ for a unit circle. Lists can only shrink locally. We use the straddling rule from the reduction. A connected subset of $C_i$ with points strictly closer and strictly farther than one from $v$ excludes $i$ from $S(v)$. An arc in $C_i$ thus excludes $i$ at every nonnormal unit neighbour of one of its interior points. Also a singleton list puts a point in the interior of its closed support, so it cannot have a unit neighbour in that support.

**Theorem.** Suppose $S(x)=A$ has size four, and at every point of $\omega_x$ the list has size at most four. There is an open arc of $\omega_x$ on which every list is contained in $A$.

Thus the two remaining colours cannot cover the circle even by their closures. No connectivity at $x$, local finiteness or regularity of the boundaries is assumed. This strengthens the [sector test](switches.md), which used noncircular connected sets through $x$. As in the earlier map arguments of [Sokolov and Voronov, §5](https://arxiv.org/abs/2502.01958), a switch forces six switches. The difficulty here is that a switch can initially be an accumulation of other switches.

## Three elementary facts

Write $P_D=\{v:S(v)\subset D\}$ for a set of labels $D$.

1. **Two labels.** If $|D|=2$, a point with list $D$ has no unit neighbour in $P_D$. Such a neighbour would also have list $D$, by singleton exclusion. A short arc about the neighbour on the first circle would carry both labels, and likewise on a reciprocal arc about the first point. Any point on the reciprocal arc sufficiently close and distinct from the first point is a nonnormal unit neighbour of the middle of the first arc, a contradiction.
2. **Four labels.** No nontrivial connected set $K$ lies in all four supports of a given set of four labels. Take two points $u,v$ in $K$ with $0<d=|u-v|<1/10$, possible by connectedness. The open lune $|z-u|<1<|z-v|$ has only the other two labels. In this lune take the arc of radius $1-d/16$ about $u$ with directions from $105^\circ$ to $255^\circ$ relative to $v-u$. Indeed the projection of each direction onto the axis is below $-1/4$, so the distance to $v$ exceeds one by squaring. The angular step of a unit chord is less than $75^\circ$. Hence every point of this connected arc has a unit neighbour on the arc. By fact 1 all lists there are singletons. They are locally constant, contradicting the unit chord.
3. **Two disjoint pairs.** Suppose $D,F$ partition $A$ into two pairs. Let $y,z\in\omega_x$ have nonparallel radii. We cannot have points with list exactly $D$ approaching $y$ off $\omega_x$ and points with list exactly $F$ approaching $z$ off $\omega_x$ at the same time.

For fact 3, near $(y,z)$ the intersection of $\omega_s$ and $\omega_t$ near $x$ is a continuous function $v(s,t)$ with $S(v(s,t))\subset A$, by transversality. If $S(s)=D$ and $S(t)=F$ then $S(v(s,t))=A$. Indeed missing all of $D$ violates fact 1 at $t$. If only one member $i$ of $D$ is present, replace $s$ by nearby points of $U_i$. Their circles miss $C_i$ and still meet $\omega_t$ locally. The resulting intersection is again in $P_F$, impossible. Interchange pairs for the other two labels.

In every small ball containing a point with list $D$ and lying in $P_D$ there is a nontrivial compact connected set of points with list $D$. To see this, join points of the two open patches by a thin closed rectangle in the ball whose two short ends lie in the respective patches. On it the difference of the distances to the two closed sets has opposite strict signs at the two ends. Its zero set contains a continuum joining the two long sides. Indeed approximate the function uniformly by piecewise affine functions on fine triangulations having no zero mesh vertex. The zero segments form paths and cycles. There are an odd number of crossings on either long side and none at the ends, so at least one path joins the long sides. A Hausdorff limit along a subsequence gives the asserted continuum in the zero set, which here is the intersection of the two supports.

Consequently there are such continua $K_n$ off $\omega_x$ tending to $\{y\}$. Take distinct points $t_m$ of list $F$ off $\omega_x$ tending to $z$. For every large $n,m$, the image $v(K_n,t_m)$ is a singleton by fact 2. This point is independent of $m$ since all of $K_n$ lies on the unit circle about it, determining a unique centre. It is independent of $n$ too, since its unit circle contains the whole tail of $t_m$. Hence it equals $x$ by continuity. But $K_n$ was disjoint from $\omega_x$. This proves fact 3.

## The six positions

Suppose for contradiction that the two labels $B$ outside $A$ meet every list on $\omega_x$. Put $k=60^\circ$, $e_j(t)=(\cos(t+jk),\sin(t+jk))$ and $y_j(t)=x+e_j(t)$, with indices modulo six. The directions $t$ for which $S(y_0(t))\cap B$ is a singleton are open and dense. Otherwise an arc carrying both labels would exclude both at its $k$-translate by straddling. At a singleton direction, the same label persists on an arc and is excluded at both adjacent translates. Thus the singleton value $\sigma(t)$ alternates as $j$ increases. The complementary set $W$ consists of whole orbits of six double positions. It is closed and nonempty by connectedness. Both singleton values approach each $r\in W$, since otherwise a whole arc of a fixed label at the adjacent position would exclude that label at $r$.

For $r\in W$ set $A_j(r)=S(y_j(r))\cap A$. Each has at most two members. With $p,q$ near $r$ define
$$
 Z_j(p,q)=x+e_{j-1}(p)+e_{j+1}(q).
$$
Then $Z_j(r,r)=y_j(r)$. It has unit neighbours $y_{j-1}(p)$ and $y_{j+1}(q)$. When both parameters have singleton values and those values differ, both $B$ labels are excluded by nonnormal arc contacts. Thus $A_j(r)$ is nonempty, by taking limits. Also, on the arc $Z_j(p,r)$ for $p$ a singleton direction, one of the two $B$ labels is excluded, and the other is supported at its neighbour $y_{j+1}(r)$. Therefore $Z_j(p,r)$ must have at least one $A$ label by singleton exclusion. If $A_j(r)$ consisted of only one label, that label would persist on the whole short arc through $y_j(r)$ by density and closedness. This is impossible at the nonnormal unit neighbour $x$. Thus each $A_j(r)$ is a pair. In particular on $W$ these pairs are locally constant by upper semicontinuity.

## Adjacent pairs are disjoint

Suppose $A_j(r)=\{a,c\}$ and $A_{j+1}(r)=\{b,c\}$. We allow $a=b$. Use angles so close to $r$ that near the two positions no further labels of $A$ occur.

On the first arc $Z_j(p,r)$ call a singleton parameter $p$ available if $a$ is missing there. On the second arc $Z_{j+1}(r,q)$ call a singleton parameter $q$ available if $b$ is missing there. Available parameters approach $r$ on each arc. Indeed if $a$ were present on the first arc at every singleton parameter in a neighbourhood then $a$ would be present on the whole short arc, impossible at $x$. Likewise for $b$.

An available $p$ puts the first arc point in $P_{\{c,i\}}$ where $i$ is the $B$ label at position $j$ at angle $p$. The other $B$ label is excluded from the arc point by contact with position $j-1$. Both $c,i$ belong to the list at $y_{j+1}(r)$, so the arc point has list exactly $\{c,i\}$. The same assertion for an available $q$ uses the $B$ label at position $j+1$ at angle $q$.

**The available parameters on both arcs all have the same $\sigma$ value locally.** Fix an available $p$ as above. If there were available $q$ tending to $r$ of the opposite value, their second arc points would have the very same pair $\{c,i\}$ and would approach $y_{j+1}(r)$. Their circles would meet the open set $P_{\{c,i\}}$ near the first arc point by translating it, contrary to fact 1. Thus all sufficiently close available $q$ have the value of $p$. This works for every available $p$ in the chosen neighbourhood, and the same argument with the roles interchanged applies to $q$.

The common value is locally constant as $r$ varies on $W$. Indeed the argument can use fixed angular neighbourhoods in which both $A$ lists can only shrink and the contacts used for exclusion are nonnormal. A fixed available $p$ remains available by openness of absence of $a$ and constancy of the pair lists on nearby members of $W$. The preceding fixed-$p$ argument then applies.

We show $r$ is isolated in $W$. Otherwise there are infinitely many distinct components $(l,u)$ of the open singleton set of the opposite value with both ends in $W$ arbitrarily close to $r$. Indeed take three distinct members of $W$ arbitrarily close to $r$. Both values accumulate at the middle one, so the interval between the extreme two contains a whole gap of the opposite value. Each resulting gap has endpoints in $W$ by local constancy on the singleton set.

Since the common available value persists at both ends, $a$ occurs throughout $Z_j(p,l)$ and $Z_j(p,u)$ for $l<p<u$. The first arc starts at $y_j(l)$ and is strictly outside $\omega_x$ in its interior. The second ends at $y_j(u)$ and is strictly inside. Indeed $|Z_j(p,q)-x|$ is greater than one for $p>q$ and smaller for $p<q$ locally. By straddling on the two closed arcs, every limiting direction $w$ of $U_a$ at $x$ satisfies
$$
 e_j(l)\cdot w\le0,\qquad e_j(u)\cdot w\ge0.
$$
For example the first arc has a fixed point at distance greater than one from $x$, forcing nearby $C_a$ points to be at distance at least one from $y_j(l)$. Squaring and passing to limiting directions gives the stated inequality. A limiting unit direction exists. The cosine $e_j(t)\cdot w$ cannot have a zero in the closure of every one of these infinitely many gaps. This proves isolation.

Rotate so that $r=0$. The two sides have opposite singleton values. The available $p,q$ therefore approach zero from the same side. First suppose both are positive. For fixed available $q>0$, $b$ is absent near $Z_{j+1}(0,q)$. For small negative $s$ the point $Z_{j+1}(s,q)$ lacks both $B$ labels by its two contacts, so lies in $C_c$. Its distance from $y_j(0)$ is strictly less than one since the derivative of its squared distance in $s$ at $s=0,q=0$ is $\sqrt3$ in radians, and the distance equals one at $s=0$ for all small $q$. Fix such a negative $s$ with the whole subarc up to zero in $C_c$.

For small available $p>0$, this fixed point is still less than a unit from $Z_j(p,0)\in C_c$. But the other end has squared distance
$$
 |Z_{j+1}(0,q)-Z_j(p,0)|^2
 = 1+8\sin(p/2)\sin(q/2)\cos((p-q)/2)>1.
$$
This contradicts straddling. If both available parameters are negative, fix $p<0$ and move along $Z_j(p,t)$ with $t>0$ small instead. The corresponding derivative at the origin is $-\sqrt3$, so again this arc lies in $C_c$ with one end closer and the other farther than one from a sufficiently close available second arc point. This proves adjacent disjointness.

## The two alternating pairs

Fix a right-hand singleton interval $(0,\delta)$ with $0\in W$, rotating again if necessary. Only its left endpoint is required to be in $W$. There are singleton parameters $q_n\to0$ of the opposite value. Put $A_j=A_j(0)$ and $y_j=y_j(0)$. The pairs alternate between two disjoint pairs $D,F$ by adjacent disjointness.

Mark $j$ if points with list exactly $A_j$ approach $y_j$. Such points are off $\omega_x$ by hypothesis. Marks cannot be adjacent by fact 3.

At an unmarked position every point $Z_j(p,q_n)$ with $0<p<\delta$ has a singleton list in $A_j$ for large $n$, after shrinking $\delta$ as needed. Indeed both outside labels are excluded and no double list in $A_j$ is possible locally. The singleton is constant in $p$ by connectedness. Taking a subsequence and using closedness, the entire arc $Z_j(p,0)$ from $p=0$ to any fixed small positive parameter lies in one $C_{c_j}$ with $c_j\in A_j$. It lies outside $\omega_x$ except at the endpoint $y_j$. Similarly $Z_j(0,p)$ lies inside and in $C_{d_j}$. Thus in a neighbourhood of $x$,
$$
 v\in C_{c_j}\ \Longrightarrow\ |v-y_j|\ge1,\qquad
 v\in C_{d_j}\ \Longrightarrow\ |v-y_j|\le1. \tag{1}
$$
They are different labels. Otherwise an open patch accumulating at $x$ would be confined locally to a circle. In limiting directions these two labels are restricted respectively to $e_j(0)\cdot w\le0$ and $e_j(0)\cdot w\ge0$.

At a marked position $j$ a short arc of $\omega_{y_j}$ about $x$ is covered by the *other* pair. Indeed near $x$ only $A$ occurs. The translated circles about the approximating double-list points cannot meet $P_{A_j}$ by fact 1, and the union of the other two closed supports is closed. Both tangent directions to this arc must therefore be available to that other pair.

First suppose all marks have the same parity, including no marks. All three positions of the opposite parity are unmarked. Their pair is restricted to two opposite closed sectors of width $60^\circ$ in limiting directions. Indeed their normals are spaced $120^\circ$ apart, and for either label the choices of sign in (1) cannot all coincide, since a limiting direction must exist. For any other choices two coincide and the third constraint is redundant.

If a mark $j$ exists, $j+3$ is unmarked. Along the arc of $\omega_{y_j}$ except at $x$, the distance to $y_{j+3}$ is strictly greater than one, by tangency of the two circles. Thus $d_{j+3}$ cannot occur there by (1). The other label of that pair would need to cover both tangent directions. A $60^\circ$ sector cannot contain antipodes. If no marks exist, both pairs are restricted to sectors totalling at most $240^\circ$, failing to cover all limiting directions at $x$.

Finally, if marks occur on both parities, there are exactly two and they are antipodal. Indeed every opposite-parity neighbour except the antipode is adjacent. Rotate so the marks are 0 and 3. Each pair now has two unmarked positions, on the two normal lines through positions 1 and 2. The two labels of a pair are restricted to opposite sectors cut out by these lines' perpendiculars. The arc at each mark requires the corresponding other pair to include the tangent direction at $90^\circ$. This direction lies strictly between the perpendiculars at $30^\circ$ and $150^\circ$. Hence both pairs must use the same two opposite sectors of width $120^\circ$. Their union misses the remaining directions.

In all cases the required coverage fails, since every direction at $x$ is a limit of directions of open patch points. This proves the theorem.

## Consequence

If no point belongs to five closures, then [the fourfold-point theorem](multiplicity.md) gives $x$ as above. There must be an open arc of the unit circle at $x$ with no outside label. On some subarc the full list is locally constant, by deleting the boundaries in the circle of the finitely many closed angular supports. This list has size two or three. A singleton would contradict its unit contact with $x$, while a four-label arc contradicts fact 2. Thus multiple support along a unit arc is necessary unless there is already a point in five closures. Neither alternative is excluded by this proof.
