# Two disjoint pairs at a fourfold point

Use six disjoint open patches with dense union, each avoiding distance one. Write $C_i$ for their closures, $S(x)$ for the list of closures at $x$, $\omega_x$ for the unit circle about $x$, and $P_D=\{y:S(y)\subset D\}$. We use [straddling](regular.md), and the [two-label fact](binary.md) that a point with both labels of a pair $D$ has no unit neighbour in $P_D$ if its full list is $D$.

A pair $D\subset S(x)$ is **present on an arc** if $\omega_x$ meets $P_D$. This is equivalent to an open arc of exact lists $D$, since no singleton in $D$ can have $x$ as a unit neighbour. Call $x$ a crossing if it has exactly four labels and two disjoint pairs present on arcs. A point is free if some label from its list is absent from its entire unit circle.

**Theorem.** Let $x$ be a crossing. Put $A=S(x)$. Then the following hold.

* The two pairs present on arcs form the unique such partition of $A$. No third pair is present on an arc. The point is isolated among points with list containing $A$.
* There are two lines through $x$ such that each of the four rays lies in an open cone near $x$ with a constant singleton list. The four lists are distinct. Opposite rays correspond to the pairs present on arcs. In each open sector between consecutive rays only the two bounding labels occur sufficiently near $x$. In fact the sector contains a compact connected subset of both supports reaching from $x$ to a positive distance, apart from the endpoint $x$ itself.
* Every unit neighbour $y$ with $S(y)=A$ is a crossing. Its two pairs are different from the pairs at $x$. On the circle about $x$ the arcs of the two different pairs at $x$ meet at $y$, one pair on each side. The reciprocal statement holds at $y$. For each possible partition different from the one at $x$ there is at most one such neighbour.

In particular the graph on crossings with fixed list $A$ and unit edges has degree at most two. Along a path without immediate reversals the three partitions repeat in cyclic order. These conclusions are local. The plane need not have a bound of four on its list sizes.

## Opposite cones and the four sectors

Suppose the pairs are $D,F$. Each label of $A$ has a contact on $\omega_x$, so $x$ is not free. Choose any unit vector $e$ with $x+e$ on a $D$ arc. In narrow open cones from $x$ around both perpendiculars to $e$, only $F$ can occur near $x$. Indeed the distances to two fixed points of the arc, one just to each side of $x+e$, strictly straddle one there. Both labels of $D$ are excluded and all nearby lists are contained in $A$.

There are no exact double lists $F$ anywhere sufficiently close to $x$. Otherwise the circles around these double points would meet the open set $P_F$ near the given $F$ arc, contrary to the two-label fact. Each cone therefore carries one constant label by connectedness. The labels are different. If the same label occupied both cones, their union with $x$ in its closed support would straddle at every point of $\omega_x$, contrary to its contact there. Interchange $D,F$ to obtain two more cones. The lines of the two pairs of cones are distinct since the labels differ.

Translate $x$ to the origin. Write $u,-u$ for the two chosen unit rays with labels $a,b$ in $D$, and $v,-v$ for the other two with labels $c,d$ in $F$. Here $u$ is perpendicular to the chosen radius of the $F$ arc, and $v$ to that of the $D$ arc. In the basis $u,v$ write $p=s u+t v$. Then, in a sufficiently small ball,
$$
 p\in C_a\Rightarrow s\ge0,\quad
 p\in C_b\Rightarrow s\le0,\quad
 p\in C_c\Rightarrow t\ge0,\quad
 p\in C_d\Rightarrow t\le0. \tag{1}
$$
Here is the detail that turns the cones into restrictions on whole supports. On a short $D$ arc about $e$, the sign of $e\cdot u$ is constant and nonzero. Suppose first it is positive. A fixed sufficiently small point on the $u$ ray is strictly inside the unit disks about all points of a smaller arc. A fixed sufficiently small point on the $-u$ ray is strictly outside. The segments to zero thus exclude $a$ on the exterior side and $b$ on the interior side of the circle near $e$, by straddling. This neighbourhood lies in $P_D$. Its two sides consequently carry exactly $b$ outside and $a$ inside.

Take a closed radial segment through $e$ from the interior ending at $e$. It lies in $C_a$. All points of $C_a$ sufficiently close to zero must be at distance at most one from $e$, since otherwise that segment would straddle. Similarly the exterior radial segment forces all nearby points of $C_b$ to be at distance at least one from $e$. The argument applies uniformly on a shorter open arc about $e$, using segments of fixed positive length. In particular the limiting directions of $C_a$ at zero lie in the intersection of the closed positive hemispheres for all those normals, hence strictly inside the positive hemisphere for $e$. The limiting directions for $C_b$ lie strictly in the negative one. Since $e$ annihilates $v$ and $e\cdot u>0$, this proves the first two implications of (1), with strict inequalities away from zero after reducing the ball. If $e\cdot u<0$ the roles reverse, giving exactly the same implications in the chosen basis. The other pair gives the last two by the same proof. This also proves isolation.

Call two labels adjacent if their rays bound a sector. In the closed sector between $u,v$, apart from the origin, only $a,c$ occur, by (1) and the cones. On every sufficiently small truncated sector $\rho\le |p|\le R$ with fixed $R$ and $0<\rho<R$, the two radial sides have distinct singleton labels. The intersection $C_a\cap C_c$ thus contains a compact connected set joining the two circular ends, by the rectangle separation argument of [binary.md](binary.md) transported by polar coordinates. Taking a Hausdorff limit as $\rho\downarrow0$ gives a continuum $K_{ac}$ containing zero and meeting the radius $R$. It stays off the two radial sides except at zero. Fix one such continuum for each of the four sectors.

## No adjacent pair can be present on an arc

Suppose $a,c$ were present on an arc. Choose an interior radius $n$ there not perpendicular to either ray. If $n\cdot u$ and $n\cdot v$ have the same sign, the two segments along the rays exclude both labels on the same side of the circle in a neighbourhood of $n$ in $P_{\{a,c\}}$. This is impossible. If the signs are opposite, one of the two perpendiculars to $n$ is a strictly positive linear combination of $u$ and $v$. Along that ray both labels are excluded near zero by straddling the arc, contrary to the sector restriction. This works for any adjacent pair.

## Exact unit neighbours with the same four labels

Take $y=n$ at unit distance from the origin, with $S(y)=A$. Neither $n\cdot u$ nor $n\cdot v$ is zero, since otherwise the corresponding open cone in a single colour would straddle at $y$. For each of the four labels, its open cone contains points strictly nearer than one to $y$ or strictly farther, according to the sign of the scalar product with its ray. Each connected subset of its support through zero must stay on the same weak side of $\omega_y$, by adjoining the cone with zero and using straddling. Opposite labels have opposite signs.

Consider the two adjacent pairs whose signs are opposite. For each, its fixed sector continuum must lie entirely on $\omega_y$, since it must stay on both weak sides. It contains an actual arc there starting at zero. Indeed the small ball used for the sector cuts out a short arc of the circle and connected subsets of an interval are intervals. The points on this arc other than zero have exactly the two sector labels. The two intervals leave zero on opposite sides since their sectors are disjoint away from zero. Hence both pairs are present on arcs at $y$. They partition $A$ and differ from the original partition.

This shows $y$ is a crossing with two arcs meeting at zero. Apply the same argument from $y$ to obtain the reciprocal assertion, using uniqueness of the pairing. For a fixed new partition every possible such neighbour would have to be the centre of a unit circle containing one and the same fixed nontrivial sector continuum at zero. Two distinct circles cannot have three common points. This proves uniqueness for that partition and all the graph assertions.

The argument uses the two disjoint pairs. [The necessary-arc theorem](necessity.md) gives a nonfree point with at least one pair present on an arc and at least four labels. It does not supply two disjoint pairs or exclude crossings.
