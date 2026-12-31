# Five labels at one point

Let $U_i$ be six disjoint open patches with dense union, each avoiding distance one. Put $C_i=\overline{U_i}$ and $S(x)=\{i:x\in C_i\}$. Write $P_T=\{z:S(z)\subset T\}$ and $\omega_x=x+S^1$. We use [straddling](regular.md) for connected sets in a single support and [facts 1 and 2](binary.md) for sets with two and four common labels respectively.

Call $x$ **free in colour $b$** if $b\in S(x)$ and $\omega_x$ misses $C_b$. Then a sufficiently small ball at $x$ can be given that colour without any unit conflict with the original support. One sufficient condition is that $C_b$ contains three arcs from $x$ with initial directions spaced $120^\circ$ apart. Every unit vector has strictly positive and strictly negative projection among those three directions, so every point of $\omega_x$ straddles their connected union.

Call an open subarc of $\omega_x$ a **pair arc at $x$** if the full list is a fixed pair $D\subset S(x)$ everywhere on the arc. It is enough to have a single $y\in\omega_x\cap P_D$ for such a pair. Indeed a singleton on this open arc would be at unit distance from its own closed support, which is impossible.

**Theorem.** Suppose no point in at least five closures has a pair arc. Then no point is in all six closures, and every point in five is free in at least one of its colours.

## Two angular states

Remove the boundaries on a given unit circle of the six closed angular supports. The remaining directions form a dense open set on which the full list is locally constant. The list there has at most three members by the four-label fact. At a separation of $60^\circ$ two such lists are disjoint by nonnormal arc contacts. In fact they cannot both have size three. At a sum $x+e+v$ of two nonparallel directions the labels on arcs about $x+e$ and $x+v$ are all excluded, again by straddling.

A sixfold centre would have no singleton or pair on a generic arc and so is impossible. At a fivefold centre $x$ put $A=S(x)$ and denote by $X$ the missing colour. Every generic direction either carries $X$ or has a triple contained in $A$. These two alternatives alternate under the $60^\circ$ rotation, because neither $X$ nor a triple can be followed by the same alternative.

Let $\mathcal T$ be the open set of directions missing $X$ and let $\mathcal X$ be the angular interior of the $X$ support. Rotation by $k=60^\circ$ exchanges the two open sets. Indeed on an open arc missing $X$, generic triples force $X$ at their rotations. Closedness gives $X$ on the entire rotated arc. In the other direction every open $X$ arc excludes $X$ throughout its rotation by nonnormal contact. This works for either sign of $k$. The remaining boundary set $W$ is closed and nowhere dense, invariant under this rotation, and approached by both states at every one of its points. To verify the last assertion note that the open absence set rotates into $\mathcal X$ in either direction, so their common invariant complement is approached by $\mathcal X$ as well as by $\mathcal T$. It is nonempty by connectedness.

Not all the triples in $\mathcal T$ can be identical. Suppose they were all $H$. Set $\gamma=2\arcsin(1/(2\sqrt3))$. The angle is an irrational multiple of $\pi$ in radians, since $2\cos\gamma=5/3$ is not an algebraic integer. There is a $t$ where $t$ and $t+\gamma$ have the same state with all needed rotations generic. Otherwise on the dense intersection of the countably many translates of the generic open set by multiples of $\gamma$ and $k$, the state would flip under $\gamma$ and hence be invariant under $2\gamma$. Its orbit is dense, impossible for two nonempty open states. For $j=0,2,4$ the points
$$
 x+e(t+jk)-e(t+\gamma+jk),\qquad e(s)=(\cos s,\sin s)
$$
form a unit equilateral triangle. The two summands at each vertex use opposite states because a half-turn flips the state. The sums therefore have lists in the same pair $A\setminus H$. This is impossible by the two-label fact. This use of the irrational rotation follows the angular argument of [OpenAI, family 158, §6](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Euclidean-plane-is-not-five-colorable-September-23-2026/build/sections/transitions.tex).

## Neighbouring fivefold centres

Suppose $y\in\omega_x$ also has five labels, missing $Y\ne X$. Then every generic triple at $x$ omits $Y$. Indeed the positions $x+e(t),y+e(t)$ are a unit apart. For generic $t$ off the two parallel directions their lists are disjoint. They cannot both be triples. If so, the triples would be complementary. Unit circles about these two positions meet transversely in two points. For all but finitely many $t$ the contact directions to these intersections are nonnormal to the two original support arcs. This follows since the intersection displacements are fixed rotations by $\pm60^\circ$ of the fixed vector $y-x$. Either intersection then excludes all six colours. Thus a triple at $x$ forces the $Y$ state at $y$, and omits $Y$. Local constancy of generic lists gives the conclusion also on the exceptional directions.

Consequently there is at most one such $Y$ among all fivefold neighbours whose missing colour differs from $X$. Otherwise every triple at $x$ would omit two fixed members of $A$ and be identical. In the case where such a $Y$ exists, **no position of $W$ at $x$ has $Y$ in its list**. Indeed at $W$ there is $X$ and at least one limiting triple omitting $Y$. Adding $Y$ would make a fivefold neighbour with a different missing colour, or a sixfold point.

## Six translated arcs

Here is the main forcing observation. Put $e_j(t)=e(t+jk)$. Let $r\in W$, and take a generic direction $h$ in $\mathcal T$ with triple $H$ on an open neighbourhood. Put $P=A\setminus H$, a pair. At the six positions
$$
 Z_l(h,r)=x+e(h)+e_l(r),\qquad 0\le l<6 ,
$$
one can select alternating labels from $P$ in the closed supports. Moreover when $h$ moves over an open interval with full list $H$, the same selection works throughout that interval.

To prove this, take small open arcs $J$ about $h$ with list $H$, and let $v$ approach $r$ with $v+lk$ in the $X$ state. For $s\in J$ the sums $Z_l(s,v)$ are in $P_P$ by nonnormal contacts with both arcs. Here the two directions are nonparallel after shrinking the parameters, since $h$ belongs to an open state and $r$ is on its invariant boundary. For $v'$ approaching $r$ with $v'+(l+1)k$ in the $X$ state, these points have unit neighbours of the form $Z_{l+1}(s',v')$ with $s'\in J$. Indeed at $v=v'=r$ and $s'=s$ the equation holds and the derivative in $s'$ of the squared distance is nonzero. The contact vector is $e_{l+2}(r)$, not parallel to $e(s)$. The implicit function theorem gives a common smaller open interval about $h$ and sufficiently close $v,v'$ on which this works.

By the two-label fact all these visible points have singleton lists, locally constant on each connected interval in $s$. The labels for the two adjacent positions are different for every sufficiently close choice of $v,v'$. More explicitly first ensure singleton lists on a fixed small interval at both positions, by applying the visibility argument in both directions. Use contacts from its middle to points inside it, shrinking the parameter neighbourhoods if necessary. Either side then forces a constant choice on the other, even if the allowed $v$ sets are disconnected. Passing to the limit gives the claimed labels in $C_i$ at $Z_l(h,r)$. The choices so obtained from the approaching open regions are locally constant in $h$ by the same argument and agree on overlaps. This proves the observation.

Suppose first that $Y$ as above exists. Choose an interval of the triple state with left endpoint $r\in W$. For even $j=0,2,4$, take $h=t+jk$ with $t>r$ close to $r$ and generic. In the observation the two labels are $Y$ and one other. At $l=j+2$ the position tends to $x+e_{j+1}(r)$, missing $Y$. Therefore at $l=j+3$ the selected label is $Y$. The points here are
$$
 x+e_j(t)-e_j(r).
$$
By density and closedness all three short arcs starting at $x$ lie in $C_Y$. Their initial directions are spaced $120^\circ$ apart, making $x$ free in $Y$.

## A switch with four-label positions

We may now assume there is no fivefold neighbour missing a colour different from $X$. At any $r\in W$ the six positions $y_j=x+e_j(r)$ each have four labels, $X$ and a triple $H_j\subset A$. Write $P_j=A\setminus H_j$. Locally about $r+jk$ every generic triple must therefore be $H_j$, by upper semicontinuity.

On each nearby component interval of $\mathcal T$ in this neighbourhood the whole list equals $H_j$. Indeed $X$ is absent and a smaller list would give a pair arc or a singleton. The two end positions on $W$ of an interval contained with its ends in the neighbourhood have the same lists as the corresponding positions at $r$ by upper semicontinuity and the four-label count.

For clarity about notation, consider an interval $(l,u)$ sufficiently close to $r$ whose endpoints are in $W$. Assume it is a component of one open state. For a position $j$ in the triple state there, apply the observation with $h=t+jk$, $l<t<u$. Using the left switch $l$, denote the selected label at the positions of parity $j$ by $a_j$, and the other by $b_j$. These are the two members of $P_j$. The two arcs
$$
 x+e_j(t)+e_{j+2}(l),\qquad x+e_j(t)+e_{j-2}(l)
$$
both carry $a_j$. They start at $x+e_{j+1}(l),x+e_{j-1}(l)$ respectively. The first moves strictly outside $\omega_x$, the second strictly inside, by the angle between summands. In particular $a_j$ is absent from $P_{j-1}\cup P_{j+1}$, since it must be present at the two endpoints as a label of $A$. The three such $a_j$ on the same parity are distinct. Equality for $j,j+2$ would join an interior and exterior arc through their common endpoint $x+e_{j+1}(l)$ in that support, excluding its label at $x$.

The corresponding selection using the right switch $u$ uses the *other* colour for the three positions of parity $j$ in the observation for that $j$. To see this, the two new arcs have the reverse inside and outside roles. The limiting directions $w$ of the open patch at $x$ for the first choice satisfy
$$
 e_{j+1}(l)\cdot w\le0,\qquad e_{j-1}(l)\cdot w\ge0
$$
by straddling, exactly as in [the two-colour circle argument](binary.md). These directions occupy a closed sector of width $120^\circ$ centred at $-Je_j(l)$, where $J$ rotates by $90^\circ$. The second choice requires the opposite sector rotated by $u-l$. If $u-l<60^\circ$ these sectors are disjoint, impossible for a common label accumulating at $x$.

### Switches cannot accumulate in this case

If $r$ were a limit of other members of $W$, there would be whole component intervals of both open states arbitrarily close to $r$. Take three nearby members of $W$ and use the two states approaching the middle one. On each interval of length below $60^\circ$ as above, both members of $P_j$ must thus be absent from the two neighbouring pairs whenever $j$ is on its triple parity. Also the three pairs on that parity each have one member appearing in the three distinct left choices, and the other appearing in the three distinct right choices.

This is impossible on five labels. Indeed the three pairs on one parity intersect pairwise, since each two must leave room for the intervening pair disjoint from both. They cannot have a common element because that would have to occur three times among just two distinct-choice rounds. Hence they are the three edges of a triangle. Every intervening pair must then be the same complementary pair, which cannot supply three distinct left choices on the opposite parity. This rules out accumulation.

### An isolated switch

Rotate so that $r=0$ is an isolated switch, with the triple state immediately to its right. At positions $j$ the triple side then has parameter $t=(-1)^j s$ for small $s>0$. Denote the two labels from the observation by $a_j$ on the positions of parity $j$ and $b_j$ on the others. The arc at $x$ with label $b_j$ is
$$
 x+e_j((-1)^j s)-e_j(0).
$$
The preceding endpoint arguments work for either sign, so $a$ has distinct entries in every three consecutive positions, and $b_j$ differs from $a_{j-1},a_j,a_{j+1}$. For the consecutive inequality use $a_j\notin P_{j+1}$.

At $x$ classify the six arcs of labels $b_j$ by distance to $y_i$. Write $N_i$ for the set of labels coming from distances below one and $F_i$ for those above one. The index test is
$$
 \begin{array}{c|c}
  (-1)^j(i-j)\bmod6 & \text{membership of } b_j \\ \hline
  1,2 & N_i\\
  0,4,5 & F_i\\
  3 & \text{neither}
 \end{array}
$$
Indeed for the nonparallel cases use the sign of $(-1)^j e_i(0)\cdot J e_j(0)$. For $i=j$ the distance is $|2e_j(0)-e_j((-1)^js)|>1$. For $i=j+3$ it equals one. If a label is in both $N_i,F_i$ the two arcs through $x$ exclude it at $y_i$, so
$$
 N_i\cap F_i\subset\{a_i,b_i\}.
$$
At $y_i$ the exterior arc has label $a_{i+(-1)^i}$ and the interior one $a_{i-(-1)^i}$, by the two angles used above. An exterior arc there cannot have the same label as a near arc at $x$, or an interior arc the same as a far arc. Indeed vary the two endpoints independently along their arcs. At one pair of parameters the distance is below one and at another it is above one. For two connected subsets of one closed support this is impossible by [the cross-distance argument](multiplicity.md) in Section 5. Thus
$$
 a_{i+(-1)^i}\notin N_i,\qquad a_{i-(-1)^i}\notin F_i .
$$

These elementary conditions force all $b_j$ equal. To see this let $D_i=\{b_i,b_{i+3}\}$, with $D_{i+3}=D_i$. For $j=i+(-1)^i$ the near set is exactly $D_j$. Thus $a_j\notin D_j$ for every $j$, since this correspondence permutes the six positions.

If two of the three sets $D$ have a colour $c$ in common, examine both indices $i,i+3$ of the third set. At each of these indices one of the first two sets is near and the other is entirely far. Thus $c$ belongs to both $\{a_i,b_i\}$ and $\{a_{i+3},b_{i+3}\}$. Since neither $a_i$ nor $a_{i+3}$ belongs to $D_i$, we have either $b_i=b_{i+3}=c$ or $a_i=a_{i+3}=c$. The latter would forbid $c$ in every $b$, since the two three-position neighbourhoods of the antipodes cover the cycle. Hence $D_i$ is the singleton $\{c\}$. Repeating with the other two pairs makes all $b$ equal.

Otherwise the three sets $D$ are disjoint. Let $d$ be the number of distinct $a$ labels. Each repeated one appears exactly twice, antipodally, and so is excluded from all $b$ labels. There are $6-d$ such repeats, leaving at most $d-1$ labels for $b$. In contrast a singleton $D_i$ uses a colour absent from all the $a$ by the same antipodal argument. There can be at most $5-d$ singleton sets. The disjoint sets therefore use at least $6-(5-d)=d+1$ labels, a contradiction.

The three even arcs at $x$ now make it free in the common colour. This finishes the proof.

For an independent finite check, [the enumeration](checks/arms.py) takes $a_0,a_1,a_2=0,1,2$ by renaming, chooses the last three $a$ from the five labels subject to the three-consecutive restriction, then each $b$ from its two remaining choices. Of 832 candidates just [eight](checks/arms.json) pass, all with $b$ constant.
