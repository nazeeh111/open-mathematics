# A compactness principle for three colours

**Theorem.** Let $K$ be a compact subset of the Euclidean plane. The following two conditions are equivalent.

1. Some open neighbourhood of $K$ has an arbitrary proper three-colouring at distance one.
2. For some $\eta>0$ the set $K$ has a three-colouring avoiding all distances in $[1-\eta,1+\eta]$.

This concerns three colours. The argument does not assert the corresponding principle for six colours.

The easy direction uses a finite net in $K$. Assign each point in a sufficiently small open neighbourhood the colour of a net point within $\eta/3$. A unit pair would give a forbidden pair of net points.

For the other direction apply [local transfer and the forest construction](rings.md) to a bounded neighbourhood $U$ as in condition 1. We use the cited spectral rigidity theorem of OpenAI only to pass from arbitrary to weak measurable colourings. We can work with the compact set
$$
 X=\{x\in K:\text{some }y\in K\text{ satisfies }|x-y|=1\}.
$$
It lies in the open visible set $W$ and contains both endpoints of every unit pair in $K$. If it is empty, compactness gives the claim. Otherwise choose a compact neighbourhood $Y$ of $X$ in $W$ and use the construction on $Y$.

## A circle of circumference three

We use the variant in which the masses $p_i$ are computed with a nonnegative smooth compactly supported kernel of integral one in the small disk. The argument in the linked construction requires only positivity, small support, total mass and a common translated kernel. Each $p_i$ is now smooth. Identify the boundary of the colour triangle with $\mathbb R/3\mathbb Z$, in cyclic order with unit edge lengths. Call the resulting map $F$. It is continuous. On the open set where $F$ takes values in the interior of an edge, a local real lift of $F$ is one of finitely many smooth expressions. We describe this point more precisely below.

Let $x,y\in Y$ be a unit pair. If the image of one endpoint is a vertex $i$, the other cannot have a positive coefficient at $i$. Indeed either $p_i=1$ at the first endpoint or $i$ is the middle of its two-edge path. In the first case the mass inequality at unit pairs makes $p_i=0$ at the other end. If the other end has $i$ as a middle vertex, the middle-vertex rule forbids positive mass at the first end. In the second case the middle-vertex rule and absence of common edges give the result directly.

If both images are interior to edges, the edges are distinct since the local forests share no edge. Write these edges as $ij,jk$ in cyclic order, with $x$ on $ij$. The vertex $j$ cannot be a middle at either end because that would share an edge. So its two coefficients are at most $p_j(x),p_j(y)$. Their sum is at most one. The arc from $F(x)$ to $F(y)$ through $j$ therefore has length at least one, and the other arc has length greater than one. We have proved
$$
 \operatorname{dist}_{\mathbb R/3\mathbb Z}(F(x),F(y))\ge1.
$$

Equality for two nonvertex images forces $p_j(x)+p_j(y)=1$ and the original $j$-masses are unchanged by the tree formula. In particular if the third mass at $x$ were positive the tree would have to be $j-i-k$ and the $j$-mass would strictly decrease. Thus $p_k(x)=0$ and similarly $p_i(y)=0$.

## The first derivative at a tight pair

Locally at such a pair write the lifted values as $j-1+p_j(x)$ and $j+1-p_j(y)$ using an integer representative of $j$. The derivative of $F$ exists at both points and the derivatives are $\nabla p_j(x)$ and $-\nabla p_j(y)$, respectively. Indeed by continuity both images stay on their edges nearby. The edge $jk$ is absent at $x$ and therefore absent in a neighbourhood of $x$ by upper semicontinuity. The coefficient of $j$ nearby is $p_j$ or $p_j-p_k$ by the tree formula. The nonnegative smooth $p_k$ has zero value and gradient at $x$. The other endpoint works the same way.

Choose a cut offset $\theta\in(0,1)$ so that each of $\theta$ and $1-\theta$ is a regular value of all three smooth masses on the plane. Sard's theorem permits this choice. Call $\theta,\theta+1,\theta+2$ the cuts on the target circle. For a tight pair of cuts oriented from $x$ to $y$ by the increment $+1$, the gradient $g_x$ of the lift at $x$ is nonzero. Write $g_y$ for the gradient at $y$ and $u=y-x$. Translating both points equally or rotating one about the other preserves the distance. Since $p_j(x)+p_j(y)=1$ is the maximum allowed mass sum, differentiation gives
$$
 g_x=g_y,\qquad g_x\cdot Ju=0,
$$
where $J$ is rotation through a right angle.

For the sign of the gradient, denote the smoothing kernel by $\psi$, using $p_j(z)=\int \psi(t)a_j(z+t)\,dt$. Almost everywhere on the open set $\psi>0$ the two indicators $a_j(x+t),a_j(y+t)$ sum to one. This holds for the fixed displacement $u$ because the density-one points of a weak colour contain no unit pair. The same separation holds with $y$ replaced by $x+u'$ for every other fixed unit direction $u'$. Consequently
$$
 a_j(x+t)\le a_j(x+t+u'-u)
$$
for almost every $t$ with $t+u'-u$ in $\{\psi>0\}$. To see this, use separation at $(x+t,y+t+u'-u)$ and equality at $(x+t+u'-u,y+t+u'-u)$. The inequality can be integrated against any nonnegative smooth test function compactly supported in $\{\psi>0\}$ for $u'$ sufficiently close to $u$. It holds there also with the opposite small rotation. Composing the two inequalities cancels the tangential displacement exactly. For $u'=R_{\pm s}u$ the combined shift is $-2(1-\cos s)u$. For sufficiently small $s$ the intermediate shifts stay inside the positivity set of $\psi$ on the chosen compact support. Divide by $2(1-\cos s)$ and let $s\to0$. This gives the weak derivative inequality
$$
 \int a_j(x+t)\,u\cdot\nabla\phi(t)\,dt\ge0
$$
for each such test function $\phi$. It applies to $\psi$ by taking $\phi_n=\psi\,\chi(n\psi)$ with a smooth nondecreasing cutoff $\chi$ equal to zero below $1$ and to one above $2$. These cutoffs converge in $W^{1,1}$ by bounded convergence since $\nabla\psi=0$ where $\psi=0$. Hence $g_x\cdot u\le0$. Nonvanishing and parallelism imply
$$
 g_x=g_y=-|g_x|u.
$$

Thus any directed path of tight cut pairs must travel straight at every step. The following perturbation exploits this fact.

## Strict separation at the cuts

On the compact set of endpoints of tight cut pairs in $X$ set
$$
 H(x)=-x\cdot g_x/|g_x|.
$$
The gradient here is intrinsic to the oriented lift, even if multiple pairs use the same endpoint. It varies continuously on this set since the pairs form a finite union of compact pieces according to the two cuts and the gradient formula on each is continuous. Extend $H$ continuously to $Y$ by the Tietze extension theorem, using zero if there are no tight cut pairs. On each directed tight cut pair $H(y)-H(x)=1$.

For all sufficiently small $s>0$ the map $F+sH$ has the following property on $X$. No unit pair is mapped into a common closed arc between consecutive cuts. Otherwise take $s_n\downarrow0$ and a converging sequence of offending pairs with the same closed arc. In the limit $F$ maps a unit pair to the endpoints of this arc since it separates by at least one. Orient this limiting pair forwards along the arc. In local lifts the differences before perturbation are at least one for all large $n$. The perturbation increases them strictly by continuity of $H$, contradicting containment in the closed arc.

Fix such an $s$. The three closed preimages cover $Y$. Take their intersections with $K$ and add $K\setminus\operatorname{int}Y$ to the first closed set. All three resulting compact subsets of $K$ avoid distance one, since points outside $\operatorname{int}Y$ have no unit neighbour in $K$. Compactness gives a common open interval about one missed by all three distance sets. Shrink it slightly and assign each point any one of its covering colours.

## Application

Voronov's [Theorem 1.2](https://arxiv.org/abs/2304.10163) rules out three colours with a forbidden interval on the union of two unit circles whose centres have distance strictly between one and two. The theorem above thus gives a second route to the [two-circle obstruction](rings.md). Its direct proof uses the same contact motion as Voronov's Section 5 but only needs separation of the continuous map from itself at each exact unit pair.
