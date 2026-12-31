# A necessary circular boundary

Let the six pairwise disjoint open sets $U_i$ have dense union in the Euclidean plane, each with no unit pair. Put $C_i=\overline{U_i}$ and $S(x)=\{i:x\in C_i\}$. Write $\omega_x$ for the unit circle about $x$. A point is *free* if $\omega_x$ misses at least one $C_i$ with $i\in S(x)$.

**Theorem.** Some point $x$ has all three properties below.

1. At least four labels belong to $S(x)$.
2. Every label of $S(x)$ occurs in some list on $\omega_x$.
3. There are two distinct labels $i,j$ in $S(x)$ and a nonempty open subarc of $\omega_x$ on which every list is exactly $\{i,j\}$.

Thus any arbitrary proper six-colouring, by [reduction to dense open patches](regular.md), implies the existence of such a system of open patches with a genuine circular boundary. The statement is necessary for the reduced colouring. It does not assign any regularity to the original colouring.

In particular there can be no such system if every unit circle has a dense set of points in the interiors of single closed supports. Even arbitrarily many boundary crossings and arbitrarily complicated accumulations are allowed under this hypothesis. This extends the obstruction for maps with finitely many intersections per boundary and additional vertex conditions in [Sokolov and Voronov, Conditions 3–5 and Theorem 1](https://arxiv.org/abs/2502.01958). Indeed local finiteness and finite intersection with each boundary leave all but finitely many points of a unit circle in region interiors, which automatically supply the required dense set. Taking all regions of a colour together gives the open patch of that colour.

## Local facts

A *pair arc* means property 3. Property 2 means the point is not free. Write $P_T=\{z:S(z)\subset T\}$. Use four earlier facts.

* Some point has at least four labels, by [the fourfold-point theorem](multiplicity.md).
* No connected subset with four fixed common labels has more than one point, by [the open-lune argument](binary.md).
* With maximum multiplicity at most four, every fourfold point has a unit neighbour with list contained in its own list, by [the two-colour circle obstruction](binary.md).
* A sixfold point always has a pair arc, by the first paragraph on angular lists in [the five-label argument](five.md). When there are no pair arcs at any point with five or more labels, every fivefold point is free.

We will also need the following two consequences of [straddling](regular.md).

**A fourfold point without a pair arc is free when the maximum multiplicity is four.** Let $A=S(x)$ at this point. The third fact gives an open subarc of $\omega_x$ with lists contained in $A$. Restrict it to an open interval of constant lists, possible by removing the boundaries of the finitely many angular supports. A singleton is excluded by its unit contact with $x$, a pair by hypothesis and four labels by the second fact. A triple $T$ therefore occurs on the entire subarc. In a neighbourhood of $x$ only $A$ is possible. Along short radial segments from $x$ in directions $w$ almost perpendicular to a radius to the interior of this arc, the distances to the arc straddle one. Indeed two fixed directions in the arc have dot products of opposite strict signs with $w$. On both opposite open cones near $x$ only the label $b\in A\setminus T$ remains. The two cones joined at $x$ in $C_b$ give straddling at every point of $\omega_x$, by choosing a nonperpendicular direction in either cone and its opposite. Thus $x$ is free in $b$.

**A visible triple has no connected continuation.** If $T$ has three labels and $\omega_x$ meets $P_T$, then in some neighbourhood of $x$ every connected subset of $\bigcap_{i\in T}C_i$ has at most one point. Indeed every point $z$ in this neighbourhood has an open arc of $\omega_z$ in $P_T$. If a connected subset contained $z$ and a different $z'$, take a point on that arc at distance different from one to $z'$ and move it slightly toward or away from $z$ to straddle the two. No colour in $T$ can occur there, absurd.

## Replacing the free points of maximum multiplicity

Suppose the maximum number of labels at a point is $m\ge4$. Let $Z$ be its closed locus. Take $D$ to be the set of all free points of $Z$. It is relatively open by local constancy of the list on $Z$, closedness of the supports and compactness of each unit circle. We give one operation on $D$. If $m=4$, assume the above local facts. It replaces patches to achieve the following properties.

* The maximum remains at most $m$, and the new locus with $m$ labels is contained in $Z\setminus D$.
* If every point with at least four labels and a pair arc was free, that property persists.

At $x\in D$ choose $b$ witnessing freedom and write $A=S(x)$, $T=A\setminus\{b\}$. The quantity
$$
 \delta_x=\inf_{v\in C_b}\big|\,|v-x|-1\,\big|
$$
is positive by closedness and compactness near the circle. Choose an open ball $B_x$ about $x$ of radius below both $\delta_x/4$ and $1/4$, on which lists are contained in $A$. In this ball the closed set $F_x=\bigcap_{i\in T}C_i$ has only singleton connected components after shrinking the ball if needed. This follows from the four-label fact for $m\ge5$. For $m=4$, the third local fact gives a unit neighbour with list contained in $A$ and this neighbour cannot have $b$ in its list. Use the visible-triple observation with $T$. In all cases $Z\cap B_x\subset F_x$.

We give the topological details of selecting disjoint replacement regions to allow for accumulation of the free points. Put $\Omega=\mathbb R^2\setminus(Z\setminus D)$, which is open. Shrink $B_x$ also to have closure in $\Omega$ and radius less than one quarter the distance to its complement when that complement is nonempty.

A compact totally disconnected metric space has a base of open and closed relative neighbourhoods. For example the sets reachable from a fixed point by finite chains of jumps shorter than $1/n$ are open and closed, decreasing, and their intersection is connected. Indeed a separation of that intersection into two nonempty compact pieces would put a sufficiently late chain set inside two positively separated neighbourhoods meeting both pieces, with its jump size below the separation. This is impossible. Thus these neighbourhoods shrink to the given point. Finite unions separate compact sets from disjoint closed sets as well.

The closed set $Z$ is totally disconnected, since the maximum lists are locally constant on it and the four-label fact applies to each list. Apply the preceding base property in compact neighbourhoods in $Z$. Cover $D$ by a sequence of compact relatively open pieces, each contained in one $B_x$, locally finite in $\Omega$. For explicit local finiteness, exhaust $\Omega$ by compact sets $M_n$ given by the closed radius-$n$ disk and distance at least $1/n$ to the complement, dropping the distance condition if that complement is empty. Cover each compact $D\cap(M_n\setminus\operatorname{int}M_{n-1})$ by finitely many such pieces within $\operatorname{int}M_{n+1}\setminus M_{n-2}$, using empty sets for nonpositive indices. Subtract all earlier pieces from each one to get a disjoint partition, dropping empty pieces. Use the same ambient layers in what follows.

Surround each compact piece $K$ by an open set $O_K$ whose closure is compact, within its assigned ball $B_x$ and layer, and disjoint from all the other closures. This is possible by using distances to the other pieces, which form a relatively closed union in $\Omega$, taking widths below one third of these distances. Choose $W_K$ with
$$
 K\subset W_K\subset\overline{W_K}\subset O_K,\qquad
 \partial W_K\cap F_x=\varnothing .
$$
Indeed use the base property on $F_x\cap\overline{O_K}$ to enclose $K$ in a relatively open and closed subset inside $O_K$. Enclose that subset in a finite union of open rectangles with closures still in $O_K$ and missing the rest of $F_x\cap\overline{O_K}$. These rectangles give $W_K$. The boundaries can therefore all be taken polygonal.

Redraw each $W_K$ in its one designated colour $b$. Formally, put $L=\overline{\bigcup_K\overline{W_K}}$. Keep $U_i\setminus L$ and adjoin the open $W_K$ assigned to $i$. This union over labels is dense and open. Indeed $L$ is the closure of the open replacements, and off $L$ we did not change the patches. No new monochromatic unit pair is possible. Each region has diameter below one and its colour $b$ is separated from its original support at unit distance by the choice of $\delta_x$. Between regions of the same label with assigned centres $x,x'$, the gap of $|x-x'|$ from one is at least $\max(\delta_x,\delta_{x'})$. This includes coincident centres. Their two radii sum to less than half that maximum. In particular every point of $\overline{W_K}$ remains free in its new colour. The gap bounds apply to the new closed supports too, since for each fixed $K$ the gap is uniform.

In $\Omega$ the replacements are locally finite. In their interiors there is just one label. On the boundary of $W_K$ the list is contained in the old list together with $b$ and lacks at least one label of $T$ by construction. Thus the maximum there is at most $m-1$. Outside $L$ lists are unchanged. At a point of $Z\setminus D$ the new list is contained in the old. Indeed along any distinct replacement regions approaching this point the radii of their assigned balls tend to zero by the distance constraint, so their assigned centres also tend to it, and the original supports are closed. This proves the first property.
For a point $p$ off $L$ originally free in colour $c$, the list is unchanged and $c$ still witnesses freedom. In fact any replacement region of colour $c$ with assigned centre $x$ stays at a gap at least $\max(\delta_p,\delta_x)-\delta_x/4\ge3\delta_p/4$ from unit distance to $p$. This also bounds the gap for all their limit points.

For the second property, a new pair arc on the circle of a point off $L$ or in $Z\setminus D$ must contain a subarc off $L$. It misses every open replacement since the latter has singleton lists. The remaining part of $L$ is contained in the countable union of the polygonal boundaries and the closed totally disconnected set $Z\setminus D$. Their intersections with a circle have empty relative interiors, so Baire's theorem gives a subarc off $L$. Thus the original point already had a pair arc with the same pair. Off $L$ the list at the centre is unchanged. The set $Z\setminus D$ contains no originally free points, so the original hypothesis rules out such a pair arc there. The second property follows, including at $\overline{W_K}$ by the new colour's freedom.

## Descent

Suppose every point in four or more closures with a pair arc is free. At maximum six, every point of $Z$ is free, so apply the operation to all of them. If the maximum is five, take $D$ to be all its free points, a relatively open set by closedness of the supports, compactness of each unit circle and local constancy of the list on $Z$. After this replacement there are no remaining fivefold points with pair arcs. Indeed every remaining fivefold point was in $Z\setminus D$ and no new pair arc there is possible. The [five-label theorem](five.md) now makes every remaining fivefold point free. Apply the operation again if needed, now to the entire fivefold locus.

At maximum four, points with pair arcs are free by inheritance. Points without them are free by the local triple-arc argument above. One last replacement leaves multiplicity at most three, contradicting [the fourfold-point theorem](multiplicity.md). This proves the claim.

The circular boundary in this theorem is a remaining obstruction to a proof of seven. The argument does not exclude a six-colouring with such a boundary.
