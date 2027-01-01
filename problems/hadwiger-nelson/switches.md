# When a fourfold point cannot have a two-colour circle

Use the open patches and closed supports $C_i$ of [the reduction](regular.md). Write $S(x)=\{i:x\in C_i\}$. A label at a point need only be present in its closed support. In particular a circle covered by two closed supports need not be partitioned into two open arcs.

**Theorem.** Suppose $S(x)=A$ has four labels, and no point of the unit circle $\omega_x$ has more than four labels. Assume that for each $a\in A$ a connected subset $K_a\subset C_a$ contains $x$ and is not contained in any unit circle. Then the two remaining closed supports cannot cover $\omega_x$.

The connectedness assumption holds, for example, if every one of the four labels reaches $x$ in the closure of an open connected region. The proof permits infinitely many changes of label around the circle. It also allows an arc on the circle to belong to additional supports.

Write $B$ for the two remaining labels. Suppose that at every point $y\in\omega_x$ the list meets $B$. We use two facts throughout. An open arc in $C_i$ excludes $i$ from the list of every nonnormal unit neighbour of an interior point of that arc. This follows by straddling. Also, singleton support puts a point in the interior of its closed support, which excludes a unit neighbour in the same support by the translation argument in [the reduction](regular.md).

## Six switches

Let $k=60^\circ$, let $e(t)$ be the unit vector at angle $t$, and put $e_j(t)=e(t+jk)$. The directions with singleton $B$-list form a dense open set. Indeed an arc carrying both labels would exclude both at its $k$-translate. A singleton persists locally and forces the opposite singleton at both adjacent positions by the arc exclusion. Thus the singleton directions alternate under rotation by $k$, and their complement $W$ consists of whole six-position orbits. It is nonempty by connectedness. Both singleton values approach every $t\in W$. Otherwise a whole arc at the translated position would carry a fixed label and exclude that label at $t$.

Rotate so that $0\in W$. Write $y_j=x+e_j(0)$, with indices modulo six. For sufficiently small $p,q$ of different singleton values at position zero, the point
$$
 Z_j(p,q)=x+e_{j-1}(p)+e_{j+1}(q)
$$
has neither $B$ label. The two summands correspond to two different singleton arcs, and the two unit contacts are nonnormal. Moreover this point is outside $\omega_x$ if $p>q$ and inside if $p<q$, by the angle between the summands. Both kinds approach $y_j$.

The set $A_j=S(y_j)\cap A$ has at most two members. No other $A$ label is present close to $y_j$. For every $a\in A_j$, some point of $K_a$ is at a distance from $y_j$ different from one. If less than one, straddling with $x$ forbids $a$ in an entire local exterior strip. If greater, it forbids $a$ in a local interior strip. Since points $Z_j$ need a label on both sides, there are exactly two members of $A_j$, each forbidden on a different side. Denote the unique possible exterior label by $c_j$ and the unique interior label by $d_j$. Thus the specified $Z_j$ have singleton lists. The same choices and side restrictions persist at every sufficiently close member of $W$, by the fixed strict distance tests and upper semicontinuity of the lists.

## Contacts between consecutive positions

We claim
$$
 c_j\notin\{c_{j+1},d_{j+1},d_{j-1}\}.
$$
In coordinates based at $x$, use radians when differentiating. Write
$$
 D(s,t)=|Z_{j+1}(s,q)-Z_j(p,t)|^2 .
$$
At $p=q=s=t=0$ the two derivatives in $s,t$ are $\sqrt3,-\sqrt3$. At $s=t$ the length is $|e(p)+e(q)-e(t)|$. It is strictly below one for $q<t<p$ and equals one at the ends. Hence for small $q<p$ the local solution $s=\Phi(t)$ of $D(s,t)=1$ is increasing, fixes $q,p$, and moves every interior point to the right.

Choose $q,p$ with opposite singleton values. Start just above $q$ with its singleton value and avoid every iterated preimage of $W$. This is possible by Baire's theorem since the increasing homeomorphism preserves nowhere dense sets under preimage. Iterates tend to $p$, so some consecutive pair $t,\Phi(t)$ has the values of $q,p$ in order. We have a unit pair of singletons $c_j,c_{j+1}$, proving the first inequality.

For the second inequality choose a singleton interval with right endpoint $r\in W$ in the small angular neighbourhood being used. Such an interval exists by taking a singleton just before zero and moving right to its first boundary. Put $q=r-\delta$ inside it and choose $r<p<r+\delta$ with the opposite singleton value. Solve
$$
 |Z_{j+1}(s,p)-Z_j(p,q)|=1 .
$$
At $s=q$ the length is $|2e(p)-e(q)|>1$ with squared excess $O(\delta^2)$. The derivative of the square in $s$ stays bounded below by a positive constant. Therefore $q-O(\delta^2)\le s<q$ and $s$ is in the same interval as $q$ for all sufficiently small $\delta$. The two singleton labels are $c_j,d_{j+1}$. Reflection exchanges the two neighbours while preserving the inside and outside, proving the last inequality.

## A test on directions at the centre

Every limiting unit direction $w$ of the open patch of a label $a$ at $x$ satisfies
$$
 e_j(0)\cdot w\le0\quad\text{if }a=c_j,\qquad
 e_j(0)\cdot w\ge0\quad\text{if }a=d_j .
$$
Here it matters that the patch could have disconnected pieces. For the first assertion suppose points $z$ of its open patch approach $x$ in directions with positive dot product bounded away from zero. Choose a fixed small interval $[q,p]$ with endpoints of opposite singleton values where this positivity persists. For $t$ near this interval solve
$$
 |Z_j(\Phi(t),t)-z|=1 .
$$
At $z=x$ the solution is the identity and the derivative of the squared length in the first angular argument is $\sqrt3$. For $z$ sufficiently close the solution is increasing and uniformly close to the identity. The length at equal arguments is strictly below one throughout the interval, hence $\Phi(t)>t$ with positive minimum displacement for fixed $z$. Start just above $q$ in its singleton set, avoiding all preimages of $W$ until exit. The first iterate reaching or passing $p$ lies in the open singleton set of $p$. The first change produces a unit conflict of label $a$ between $z$ and an exterior point $Z_j$. For the inward case a negative projection gives the reverse inequality and a decreasing sequence of iterates starting just below $p$, using the same increasing map. This proves both tests.

Each label needs at least one limiting direction and between them the four direction sets cover the direction circle, by density. No exterior label can occur three times. They would have to be alternating occurrences and the three outer normals then sum to zero and span the plane.

## The last word

Rename the four labels $0,1,2,3$. Up to rotation, reflection and renaming, the exterior words with no equal neighbours and no label used more than twice are below. The middle column lists the choices for each successive inward letter, excluding the three nearby exterior letters. A string such as $23$ means either $2$ or $3$.

| Exterior | Inward choices | Words passing the direction test |
|---|---|---|
| 010123 | 2, 23, 23, 3, 0, 1 | 223301 |
| 010212 | 3, 23, 3, 3, 03, 3 | none |
| 010213 | 2, 23, 3, 3, 0, 2 | none |
| 010232 | 3, 23, 3, 1, 01, 1 | none |
| 012012 | 3, 3, 3, 3, 3, 3 | none |
| 012013 | 2, 3, 3, 3, 2, 2 | none |

The table can be checked by [a finite enumeration](checks/switches.py). Number rays $t=0,\ldots,5$ at angles $30^\circ+tk$. Start each label with all six rays. An exterior occurrence at $j$ retains only $j+1,j+2,j+3,j+4$ modulo six and an interior occurrence retains $j+4,j+5,j,j+1$. Require nonemptiness for each label, and containment of each pair of consecutive rays in at least one label's remaining set. This tests exactly the angular conditions since each constraint is a closed semicircle with endpoints among the six rays.

For the survivor, the possible directions in degrees for labels $0,1,2,3$ respectively are
$$
 [210,270],\quad[270,330],\quad[-30,90],\quad[90,210].
$$
If the switch at zero were a limit of other switches, these four restrictions would also hold rotated by an arbitrarily small nonzero common angle with the same labels, as shown above. The four intersections no longer cover the direction circle.

Thus the switch is isolated. Both sides now have open singleton intervals of opposite values right up to zero. The continuous path $Z_j(-t,t)$ for all sufficiently small $t>0$ lies in $C_{d_j}$ strictly inside $\omega_x$, and its limit is $y_j$. Straddling this path with its endpoint shows that every point of $C_{d_j}$ sufficiently close to $x$ has distance at most one from $y_j$.

At $90^\circ$ only labels $2$ and $3$ remain. These are $d_0,d_3$ for two antipodal switches. Points $x+h e(90^\circ)$ for small positive $h$ are at distance $\sqrt{1+h^2}>1$ from both, so neither label can occur. Nor can $0$ or $1$ occur along a sequence of these points tending to $x$, since a limiting direction in a closed support is also a limiting direction of its open patch by approximation. This contradicts coverage.

The final comparison uses the curvature of the two exact unit circles. The directional inequalities alone permit the surviving word. This theorem leaves open points with missing arcs of the two-colour cover, disconnected accumulation in a label, or still higher multiplicity on the circle.
