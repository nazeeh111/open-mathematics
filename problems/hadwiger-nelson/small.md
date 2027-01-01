# The left endpoint for two unit circles

Let $K_d$ be the union of two unit circumferences with centres $d$ apart. Continue to use degrees and put $k=60^\circ$. There is a number
$$
 0.630119219646955 < d_0 < 0.630119219646956
$$
such that, for $0\le d<1$, **some open neighbourhood of $K_d$ is three-colourable exactly when $d<d_0$**. Together with [the right endpoint](bicycle.md), the entire closed obstruction interval is $[d_0,\sqrt7]$. Equivalently these are exactly the separations for which *every* positive forbidden interval about one on the two circumferences requires at least four colours. The statement about neighbourhoods includes unrestricted colourings.

We give an exact equation for $d_0$ below. The value comes from a four-step walk in angle space. At its critical value the same walk supplies the endpoints of a sector construction on the other side.

## The two contact branches

Suppose $0<d<1$. Set $x(s)=(\cos s,\sin s)$ and $y(t)=(d-\cos t,\sin t)$. Write
$$
 D(s)=1+d^2-2d\cos s,\quad
 \Theta(s)=\arg(d-\cos s+i\sin s),\quad
 \alpha(s)=\arccos(\sqrt{D(s)}/2)
$$
with the continuous argument satisfying $\Theta(0)=180^\circ$. The two contacts $|x(s)-y(t)|=1$ have parameters
$$
 t=g(s)=\Theta(s)-\alpha(s),\qquad t=h(s)=\Theta(s)+\alpha(s)
$$
modulo $360^\circ$. These are strictly decreasing smooth functions with $g(s+360^\circ)=g(s)-360^\circ$ and likewise for $h$. Indeed the circles determining either contact meet transversely since $0<1-d\le\sqrt D\le1+d<2$. The same is true with the roles exchanged, so neither derivative can vanish. The total change of the argument is $-360^\circ$.

For fixed $s$ there is precisely one contact with $0<s+t<180^\circ$, namely $g(s)$. At $s+t=0$ the distance is at least $2-d>1$, and at $s+t=180^\circ$ it is $d<1$. The total number of contacts per turn is two. At $s=0$ the lower branch is in the stated interval and it never crosses its endpoints. The same description with the roles exchanged proves $g(g(s))=s$. Reflection gives $h(s)=360^\circ-g(-s)$.

Let
$$
 a=30^\circ-\arcsin(d/2),\qquad \gamma=\arccos((1+d)/2).
$$
The upper intersection of the two circles has both parameters $s_0=60^\circ+a=\arccos(d/2)$. At that point the contacts on the other circle are the two $60^\circ$ neighbours, so $g(s_0)=a$ and $h(s_0)=s_0+k$. Also $g(a)=s_0$ and $g(\gamma)=\gamma$.

## The equation

Define $b=g(k-a)$. The number $d_0$ is the unique solution in $[3/5,\sqrt3-1]$ of
$$
 b=k-\gamma. \tag{1}
$$
Equivalently $|x(k-a)-y(k-\gamma)|=1$ because the sum of these angles lies in $(0,180^\circ)$. As $d$ increases, $a,\gamma$ strictly decrease. Also $g_d(k-a)$ strictly decreases, where the subscript records which separation is used. In fact, differentiating at a fixed $s=k-a$ with angles in radians gives
$$
 \partial_d g_d(s)= -\sin s/D +(d-\cos s)/\sqrt{D(4-D)}<0.
$$
Here $30^\circ\le s\le s_0$, $D\le1$, $\cos s\ge d/2$, and $\sin s\ge1/2$. The additional change of the argument $k-a$ also decreases the value of $g_d$. The sign of $b-(k-\gamma)$ agrees with that of $|x(k-a)-y(k-\gamma)|^2-1$ by the branch description. [Rational interval arithmetic](checks/sectors.py) at the two displayed decimal endpoints gives positive and negative signs respectively. This proves existence, uniqueness and the enclosure without numerical inversion of a trigonometric function.

## What a colouring implies

Suppose an open neighbourhood has a proper three-colouring. Use the [triangle map](interval.md) on a compact neighbourhood of $K_d$ small enough to consist of visible points. All points of $K_d$ have a neighbour on their own circle. The map takes values in $\mathbb R/3\mathbb Z$ and separates each unit pair by circular distance at least one. Let $A,B$ be real lifts along $x(s),y(t)$. We write $\deg A=m$ if $A(s+360^\circ)=A(s)+3m$.

There is an integer $n$ with
$$
 3n+1\le A(s+k)-A(s)\le3n+2\quad\text{for all }s.
$$
The inequalities follow by continuity. Reverse the target orientation if needed to have $n\ge0$. Then $m=6n+3$. To see strictness at both ends of $6n+2\le m\le6n+4$, vary the radius of the first circle slightly, preserving the degree. The lift can be taken continuously on the parameter strip. The angular unit step varies through $k$ as $2\arcsin(1/(2r))$ varies. The same increment interval persists by continuity. Averaging the increment over a turn gives $3m$ times the angular step divided by $360^\circ$, by subtracting the linear part of the lift. Neither endpoint can be attained at the central radius.

Both $A(s)-B(g(s))$ and $A(s)-B(h(s))$ are continuous in $s$ and lie in intervals of length one between forbidden values. The degree of $B$ is therefore $-m$, since $g$ decreases by a turn. Its $k$-increments must lie in $[-3n-2,-3n-1]$ by summing six increments. Normalize $B(s_0)=A(s_0)$ at the intersection. The contacts at $s_0$ now identify the intervals for all $s$,
$$
 -3n-2\le A(s)-B(g(s))\le-3n-1,\qquad
 3n+1\le A(s)-B(h(s))\le3n+2.
$$
Define $f(s)=(A(s)+B(-s))/2$ and $H(s)=g(-s)$. Then
$$
 3n+1\le f(s+k)-f(s)\le3n+2,\qquad
 6n+\tfrac52\le f(H(s))-f(s)\le6n+\tfrac72. \tag{2}
$$
For the second inequality use $g(H(s))=-s$ and $h(s)=360^\circ-H(s)$, so that twice the increment equals
$$
 [A(H(s))-B(-s)]-[A(s)-B(h(s))]+3m.
$$
If $d\ge\sqrt3-1$, there is an $s$ with $H(s)=s+k$. Indeed $H(-\gamma)+\gamma=2\gamma\le k$, while $H(0)>90^\circ$. This contradicts (2).

## A convex return map

It remains to exclude $d_0<d<\sqrt3-1$. On $I=[-k-a,-a]$ put $T(s)=H(s)-k$ and extend by $T(s+k)=T(s)+k$. This extension is continuous and strictly increasing, because the endpoints of $I$ go to $-k+a,a$. The increment $T(s)-s$ lies in $(0,k)$. For the lower bound put $r=-s$ and recall that at a contact with $r+g(r)\in(0,180^\circ)$ the vector sum of length $2\cos((r+g(r))/2)$ differs from a vector of length $d$ by a unit vector. Thus $r+g(r)\ge 2\gamma>k$. The upper bound follows from the convexity below and the endpoint increments $2a<k$.

In radians on $a\le r\le k+a$ the function $g$ is strictly convex. Direct differentiation gives
$$
 g''(r)=\frac{d(1-d^2)\sin r}{D^2}
 +\frac{d\cos r}{\sqrt{D(4-D)}}
 -\frac{2d^2\sin^2r(2-D)}{[D(4-D)]^{3/2}}.
$$
Here $0<D\le1$. The last term in magnitude is smaller than the first because
$$
 \frac{2d\sin r\,(2-D)\sqrt D}{(4-D)^{3/2}}
 \le\frac{2\cdot(3/4)\cdot(10/9)}{3\sqrt3}<\frac7{16}<1-d^2,
$$
where $(2-D)\sqrt D\le10/9$ by maximizing its square. Hence $T$ is convex on each translate of $I$ by an integer multiple of $k$.

We claim $T^4(s)<s+k$ everywhere, with superscripts denoting iteration. It suffices to check $s=-a$. Indeed subdivide one period at all points where one of $s,T(s),T^2(s),T^3(s)$ is a translate of $-a$ by a multiple of $k$. There are finitely many by strict increase. On each piece $T^4$ is a composition of increasing convex maps, so $T^4(s)-s$ is maximized at some endpoint. At such an endpoint the strict comparison is equivalent to that for $-a$ by commuting the iterates with one another and with translation by $k$, then using strict increase.

At $-a$ the successive values are $a$, $b$ and $g(k-b)$. Indeed $a,b\in[-a,k-a]$, where $T(s)=g(k-s)$. For $b$ this follows from $a<b<k-\gamma<k-a$, using $a<\gamma$, monotonicity of $g$ and (1). In particular $k-b>\gamma$ gives
$$
 T^3(-a)=g(k-b)<k-b,\qquad T(k-b)=g(b)=k-a .
$$
Applying $T$ proves the claim.

Now iterate $T$ but reduce each step back into $[-k-a,-a)$ by subtracting $k$ if necessary. Each unreduced step on $I$ increases $f$ by at least $3n+1/2$ by (2). Each reduction costs at most $3n+2$. By compactness and periodicity $T^4(s)\le s+k-\delta$ for some $\delta>0$. Consequently in $4N$ steps the number of reductions is at most $N(1-\delta/k)+1$, by comparing the unreduced and reduced endpoints. Even for $n=0$, the total gain tends to infinity, contradicting boundedness on $I$.

An open neighbourhood at $d=d_0$ would contain both circles for some slightly larger separation. This excludes the endpoint as well.

## The construction below the threshold

For $d=0$, nine closed $40^\circ$ arcs with cyclic labels suffice. For $0<d<d_0$, take a strictly increasing list $\xi_i$ of angles, indexed by the integers, with $\xi_{i+18}=\xi_i+360^\circ$. The required conditions are
$$
 \xi_{i+2}<\xi_i+k<\xi_{i+4},\qquad
 \xi_{i+5}<H(\xi_i)<\xi_{i+7}. \tag{3}
$$
Write $N(s)=i$ on the **closed** interval $[\xi_i,\xi_{i+1}]$, allowing both indices at each cut. For any endpoint choices, (3) and monotonicity imply that $N(s+k)-N(s)$ lies between 2 and 4, and $N(H(s))-N(s)$ between 5 and 7. Use doubled phases $N(s)$ on $x(s)$ and $9+N(-t)$ on $y(t)$, taken modulo 6. On one circle the signed phase differences at unit distance are $2,3,4$ modulo 6. For a cross contact $t=g(s)$ we have $H(-t)=s$, so its difference is also $2,3,4$ modulo 6. For $t=h(s)$ use $-t=H(s)-360^\circ$ and the same conclusion follows. Give phases $0,1$ the first label, $2,3$ the second, and $4,5$ the third. Points at cuts or intersections can use any prescribed label. The three unions of closed arcs are compact and avoid unit distance, so they yield the claimed neighbourhood and interval colourings.

Use $\xi_{1-i}=-\xi_i$ and prescribe the first nine positive angles. At $0<d\le2/5$ use, in degrees,
$$
 7.5,\ 30,\ 45,\ 60,\ 82.5,\ 105,\ 127.5,\ 142.5,\ 165.
$$
For $2/5\le d<d_0$ let $a_*,\gamma_*$ be the values of $a,\gamma$ **at $d_0$**. Start with
$$
 a_*,\ k-\gamma_*,\ \gamma_*,\ k-a_*,\ k+a_*,\
 90,\ 120,\ 142.5,\ 165 .
$$
Increase entries 3, 4 and 5 by the same sufficiently small positive angle, then reflect and repeat. The margin can depend on $d$.

### Checking the templates

Here are the exact instructions for the [rational checker](checks/sectors.py). They require only square roots since all the fixed angles are obtained by addition or halving starting from $30^\circ$, and the two special angles have algebraic sine and cosine as above. Set
$$
 P_{ij}(d)=(\cos\xi_i+\cos\xi_j-d)^2+(\sin\xi_i+\sin\xi_j)^2-1 .
$$
For $0<\xi_j-\xi_i<180^\circ$ the sign is positive exactly when $\xi_j<H(\xi_i)$, by the uniqueness of the first contact starting at $-\xi_i$. At gaps of at least $180^\circ$ the upper test holds automatically for $j=i+7$. The lower test checks a positive sine of the gap and a gap less than one turn. All consecutive gaps are less than $45^\circ$.

For the upper test check strict negativity of the quadratic at both endpoints of the interval of $d$, which suffices by convexity. For the lower test bound the squared distance from the interval of $d$ to the enclosed cosine sum and add the squared distance from zero to the enclosed sine sum. Require the result to exceed one. The exceptions to these strict interval comparisons have exact explanations.

* For the first list at $i=15$ the upper polynomial is $d(d-2)$.
* For the second list at $i=14,\ldots,18$ the lower polynomial vanishes at $d_0$. The five identities are $g(k+a_*)=a_*$, $g(k-a_*)=k-\gamma_*$, $g(\gamma_*)=\gamma_*$ and the two reverse contacts, all evaluated at $d_0$. The cosine sum is strictly greater than $d_0$ in each case. Thus the polynomial is positive for all smaller $d$.

The first inequalities of (3) are checked by cosines of gaps under $180^\circ$. For the second list $\xi_{i+4}-\xi_i=k$ at $i=1,14,15,16,17,18$ before perturbation. All six gaps increase strictly under the prescribed change. All other comparisons are already strict and survive sufficiently small perturbation. These checks complete the construction. The [output](checks/sectors.json) records the bracket, the counts for the five- and seven-step tests, and the number of gaps requiring a perturbation. The ordinary two- and four-step checks are performed without a tally.


## Independent polynomial isolation

The left endpoint is also the unique zero in $[3/5,2/3]$ of
$$
 3d^8-15d^6+33d^4-21d^2+4.
$$
Indeed put $r=\sqrt{4-d^2}$, $p=\sqrt{4-(1-d)^2}$ and $q=\sqrt{4-(1+d)^2}$. The addition formulas give four times the squared-distance residual of (1) as $(r+q-\sqrt3 d)^2-p^2$. Its sign equals that of $(r-\sqrt3 d)-(p-q)$ since the sum factor is positive. Squaring these two nonnegative terms and dividing by two gives $pq-(1-2d^2+\sqrt3 dr)$. Squaring the compared quantities once more and dividing by two gives $4-9d^2-(1-2d^2)\sqrt3 dr$. Here $4-9d^2\ge0$ and $1-2d^2>0$. A final comparison of squares gives four times the displayed polynomial. No sign changes are lost. The independent [integer and fraction check](checks/crosscheck.py) verifies the original bracket and the narrower one with lower endpoint $0.63011921964695508146907417479015630063$ and width $10^{-38}$.
