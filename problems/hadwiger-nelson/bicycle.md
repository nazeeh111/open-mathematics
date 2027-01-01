# How far apart can two unit circles force a fourth colour?

Let $K_d$ be two circumferences of radius one in the Euclidean plane with centres at distance $d$. All graphs below have edges at distance exactly one. We require a colouring on some open set containing the two circles. There is no regularity condition on the colouring.

**Theorem.** For $d\ge1$, some open neighbourhood of $K_d$ is three-colourable if and only if $d>\sqrt7$. Equivalently, for $1\le d\le\sqrt7$, every open neighbourhood contains a finite graph requiring at least four colours. The same threshold holds for three-colouring $K_d$ itself with some positive interval of forbidden distances about one.

The compact-set equivalence is proved in [the interval principle](interval.md). The proof below also gives both versions directly. Neither version asserts the chromatic number on the exact circumferences with a single forbidden distance. In that problem the small transverse perturbations used here are unavailable.

The proof for $1<d<2$ follows the motion in [Voronov, Theorem 1.2 and Section 5](https://arxiv.org/abs/2304.10163), as explained in [the two-circle lemma](rings.md). Voronov's Remark 5.1 reports numerical tests at $0.8\le d\le2.65$ for a fixed forbidden interval. Here we determine the right endpoint when the interval can be arbitrarily short. The [local transfer](rings.md) uses OpenAI's spectral rigidity theorem.

## Facing arcs

Use degrees for angles. Put $k=60^\circ$. Write the points of the facing arcs as
$$
 x(s)=(\cos s,\sin s),\qquad y(t)=(d-\cos t,\sin t).
$$
Both parameters increase upwards near zero. Suppose $2<d<\sqrt7$. By [the triangle-map construction and its separation estimate](interval.md), any proper three-colouring of a neighbourhood gives a continuous map $F:K_d\to\mathbb R/3\mathbb Z$ taking points one unit apart to circular distance at least one. Choose real lifts $a,b$ along the two parametrizations, with arguments on the entire real line. For one circle, $a(s+k)-a(s)$ lies in a single interval $[1+3n,2+3n]$ by continuity, with integer $n$. In particular it is either always at least one or always at most minus one. The same holds for $b$.

A contact means $|x(s)-y(t)|=1$. Use the principal angles in $[-180^\circ,180^\circ]$. The projection of the set of contacts onto either coordinate is $[-\phi,\phi]$, where
$$
 \phi=\arccos\frac{d^2-3}{2d}.
$$
Indeed $|x(s)-(d,0)|\le 2$ is necessary and sufficient. For each $s$ the two solutions are
$$
 g(s)=\theta(s)-\alpha(s),\qquad h(s)=\theta(s)+\alpha(s),
$$
$$
 \theta(s)=\arctan\frac{\sin s}{d-\cos s},\qquad
 \alpha(s)=\arccos\frac{\sqrt{1+d^2-2d\cos s}}{2}.
$$
These are continuous and meet at the endpoints. They use the principal angles since $|\theta|<90^\circ$ and $0\le\alpha<90^\circ$. Hence the contact set is connected, and all differences $a(s)-b(t)$ at contacts lie in one interval of length one.

The signs of the two increments must agree. Indeed there is a contact with $s+t=k$. At $s=t=k/2$ the distance is $d-\sqrt3<1$. At $s=k,t=0$ its square is $(d-3/2)^2+3/4>1$. Use continuity. The reflected, exchanged pair $(-t,-s)$ is another contact. Subtracting the two lift differences gives
$$
 (a(s)-a(-t))-(b(t)-b(-s)).
$$
Opposite signs would give absolute value at least two. Reflect the target circle if necessary so both increments are positive. Put $f=(a+b)/2$. Exchanging the two arguments in a contact still gives a contact, so
$$
 f(s+k)\ge f(s)+1,\qquad |f(s)-f(t)|\le 1/2\quad\text{at every contact}. \tag{1}
$$
Here the first inequality holds for every real $s$.

## A bounded walk with unbounded increase

One contact followed by a $k$-step gives a gain of at least $1/2$ in $f$. Two contacts followed by a $k$-step give a gain of at least zero. We use the two maps
$$
 A(s)=k+g(s),\qquad B(s)=k+g(g(s)).
$$
Both are defined on the projected interval. We prove that on a suitable compact subinterval a walk can use $A$ infinitely often while staying inside. This contradicts boundedness of $f$.

Let
$$
 \eta=\theta(\phi),\qquad
 \tau=\arccos\frac{d^2-2}{2d},\qquad
 l=k-\phi,\qquad p=h(-\tau).
$$
The geometric identities needed below are
$$
 \sin\eta=\tfrac12\sin\phi,\qquad
 \alpha(\tau)=k/2,\qquad \eta<\tau<\phi.
$$
The sine formula follows by resolving the vector from the second centre to the first circle along the vertical axis. For $\eta<\tau$, compare the positive cosines
$\cos\eta=(d^2+3)/(4d)$ and $\cos\tau=(d^2-2)/(2d)$, using $d^2<7$. The remaining comparisons follow directly.

The function $g$ is strictly increasing on $[-\eta,\phi]$ from $-\phi$ to $\eta$. To verify this, the only interior critical point of the lower branch is at the minimum $-\phi$. Indeed on the smooth contact curve a horizontal tangent means tangency of the first circle to the unit circle about $y(t)$, hence $|y(t)|=2$ and $t=\pm\phi$. The unique contacts at these two levels have first coordinates $-\eta$ and $\eta$ respectively. The unique contact at $t=-\phi$ is on the lower branch because at $s=-\eta$ there are two distinct solutions and $-\phi$ is the minimum possible second coordinate. The contact at $+\phi$ similarly lies on the upper branch. On $(-\eta,\phi)$ the lower branch thus has no critical point, and it is strictly increasing. Its endpoint values are $g(-\phi)=-\eta$, $g(\phi)=\eta$. For $s\in[-\eta,\phi]$, $s$ is the larger of the two solutions at the argument $g(s)$, since for $t\in[-\phi,\eta]$ the larger solution $h(t)$ runs from $-\eta$ to $\phi$ by symmetry $h(t)=-g(-t)$. Thus
$$
 g(g(s))=s-2\alpha(g(s)).
$$

The start $l$ lies above $-\eta$. Indeed $\phi<90^\circ$ and $\cos(\phi-\eta)=\cos\phi\cos\eta+\sin^2\phi/2>1/2$ since $\cos\eta>\cos\phi/2$. We have $g(p)=-\tau$ and $p<\phi$ by the inverse relation on the stated intervals. Also $B(p)=p$ since $\alpha(-\tau)=k/2$, and so $l\le p$ because every value of $B$ is at least $l$. For every $p<s\le\phi$, strict increase gives $-\tau<g(s)\le\eta<\tau$. Therefore
$$
 B(s)=s+k-2\alpha(g(s))<s\qquad (p<s\le\phi).
$$
Finally
$$
 A(p)=k-\tau<\phi,
$$
because $\tau>\eta$ and $\phi+\eta>k$. For the latter inequality observe that $\phi$ decreases with $d$, as does $\eta$ by the sine formula. At $d=\sqrt7$ we have $\cos\phi=2/\sqrt7$ and $\cos\eta=5/(2\sqrt7)$, giving $\phi+\eta=k$. Choose $\varepsilon>0$ with $p+\varepsilon<\phi$ and $A(p+\varepsilon)<\phi$. This is possible since $p=h(-\tau)<\phi$. Starting at $l$, apply $A$ when $s\le p+\varepsilon$ and $B$ otherwise. Every resulting point is at least $l$. The upper bound $\phi$ follows by monotonicity for $A$ and strict decrease for $B$. On $[p+\varepsilon,\phi]$ the decrease $s-B(s)$ has a strictly positive minimum. There cannot be an infinite tail consisting entirely of $B$-steps. This proves the contradiction by (1).

The cases $d=1,2,\sqrt7$ follow by moving one centre a sufficiently small distance into an already forbidden strict range, staying inside the given open neighbourhood. Compactness of the product of discrete colour sets gives the finite graph assertion.

## Construction beyond the threshold

Choose $d'$ with $\sqrt7<d'<\min(d,3)$ and compute
$$
 \phi'=\arccos\frac{(d')^2-3}{2d'},\qquad
 \gamma'=\arccos\frac{(d')^2+3}{4d'}.
$$
Both angles strictly decrease with $d'$ on this range. At $\sqrt7$ their sum equals $k$, so choose $\gamma'<w<k-\phi'$. The facing points involved in any cross contact have angles in $[-\phi',\phi']$ by the projection formula, also when $d=3$. There are no cross contacts when $d>3$.

On the first circle make a cut at $w$ and on the second at $-w$. Choose a common length $L$ strictly between $\max(30^\circ,\phi'+w)$ and $60^\circ$. On each circle put two consecutive closed arcs of length $L$ about its cut, one on each side. The remaining seven arcs each have length $(360^\circ-2L)/7$. Label the nine arcs cyclically by three colours. In increasing angle order let the two distinguished arcs have labels $(0,1)$ on the first circle and $(1,2)$ on the second. Every arc has length strictly between $30^\circ$ and $60^\circ$. Equal-colour closed arcs on one circle therefore contain no unit pair, because two intervening arcs have total length greater than $60^\circ$.

Only the two distinguished arcs on either side can participate in a cross contact. The only common label requires $s\ge w$ and $t\le-w$. For such a putative contact the squared distance is at least
$$
 (d'-2\cos w)^2+4\sin^2w=(d')^2+4-4d'\cos w>1.
$$
Here $|s|,|t|\le\phi'<90^\circ$, and $w>\gamma'$. This contradiction shows the three compact colour sets avoid unit distance. Hence they miss an entire interval about one, and sufficiently small open thickenings still avoid one. Assigning the least available label covers every endpoint.

For the converse interval statement in all cases, a colouring of the compact set avoiding a positive interval would extend by a finite net to a properly coloured open neighbourhood. This is the easy direction of the [interval principle](interval.md).
