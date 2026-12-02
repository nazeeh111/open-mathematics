# Strict adjacent-horizon comparison for one selection

For one selection, $\operatorname{val}(1,n+1)<\operatorname{val}(1,n)$ for every $n\ge 1$. The proof compares the exact finite-horizon recurrence on two meshes of total length one.

## Exact scalar recurrence

For $n\ge 2$, let $a_n$ be the Hill–Kertz parameter for which the orbit
$$
v_0=1,\qquad v_{i+1}=\frac{n-1}{n}v_i^{\,n/(n-1)}-\frac{a_n}{n},
\qquad i=0,\ldots,n-1
$$
has nonnegative entries and $v_n=0$. The finite-horizon identity is $\operatorname{val}(1,n)=1/(1+a_n)$. In Correa et al. this is their equation (9) with $v_i=x_i^{n-1}$ and $a_n=\alpha_n$. Their constant is $n(1-v_1)=1+a_n$. Jiang–Ma–Zhang recover the recurrence through their exact flow characterization in Lemmas 4.9–4.11. Their Lemma 4.12 compares doubling horizons. [Correa et al., Section 4](https://www.dii.uchile.cl/~jcorrea/papers/Journals/2021CFHOV.pdf), [Jiang–Ma–Zhang, Section 4.4](https://arxiv.org/html/2205.00588v5).

The parameter $a_n$ is positive because the update keeps every positive entry positive when $a_n\le 0$. The individual updates increase strictly with the current entry and, for positive mesh lengths, decrease strictly with the parameter. In particular two distinct parameters cannot both give nonnegative orbits ending at zero.

## A pair of successive steps

Fix $a>0$. For $0\le h<1$ and $x\in[0,1]$ put
$$
f_h(x)=(1-h)x^{1/(1-h)}-ha.
$$
The dependence on $a$ is suppressed in $f_h$. The update is strictly increasing in $x$ and satisfies $f_h(x)\le x$. Take $0\le h\le s<1$ and suppose the two-step orbit from $x$ has nonnegative entries. Replace $(h,s)$ by $(h+t,s-t)$ for $0\le t\le(s-h)/2$. The two-step endpoint is nondecreasing along this replacement and strictly improves whenever $h<s$ and $t>0$.

To prove this, use $h,s$ for the current lengths along the replacement, set $r=1-h$, $u=1-s$, $z=x^{1/r}$, and $y=f_h(x)=rz-ha$. Wherever $y>0$, the derivative of the endpoint in the direction of increasing $h$ and decreasing $s$, divided by the positive factor $y^{s/u}$, is
$$
D=a(y^{-s/u}-1)+y(1-\log y/u)-z(1-\log z).
$$
At fixed $h,s,x$, its value at $a=0$ satisfies
$$
D\big|_{a=0}
=z\big[-h+(1-r/u)\log z-(r/u)\log r\big]\ge0.
$$
Indeed $r\ge u$, $\log z\le0$, and $-\log r\ge h$. At parameter values for which $y>0$, direct differentiation gives
$$
u\partial_a D=u(y^{-s/u}-1)
        +ahs\,y^{-1/u}+h(s+\log y)
        \ge (h-s)\log y+hs\ge0,
$$
using $e^w\ge 1+w$ and $y\le 1$. If $h,s>0$, then $\partial_aD>0$, so $D>0$ at the fixed $a>0$.

When $h<s$, the second length stays strictly positive throughout the replacement. Its initial endpoint is nonnegative, so its initial input $y$ is positive. If $y$ first reached zero during the replacement, the two-step endpoint would tend to $-(s-t)a<0$ there, which is impossible because it is nondecreasing up to that point. The derivative therefore applies throughout the interior of the replacement, with $h,s>0$ after any positive transfer. This proves the comparison and preserves nonnegativity of both entries.

## Convergence to the finer uniform mesh

Fix $n\ge2$ and take $a=a_n$. Apply updates from $1$ along the nondecreasing mesh
$$
(0,1/n,\ldots,1/n)
$$
with $n+1$ lengths. Since $f_0$ is the identity, the orbit is nonnegative and ends at zero. Repeatedly run through adjacent pairs from left to right, averaging the lengths of each pair. The mesh stays nondecreasing and its lengths sum to one. The two-step comparison preserves nonnegativity and never decreases the endpoint of a pair, so monotonicity in the input keeps every subsequent orbit entry nondecreasing during each such change. The first averaging gives a strict increase, which propagates to the terminal entry because all subsequent updates are strictly increasing. The terminal entry stays bounded below by this positive value.

The sum of squared deviations of the lengths from their common mean $1/(n+1)$ decreases by $(s-h)^2/2$ at an update of $(h,s)$. Thus the pair gaps at the times of their updates tend to zero, and each coordinate change tends to zero. There are $n$ updates in each sweep, so each pair gap at the start of a sweep also tends to zero. The fixed sum then forces convergence to the uniform mesh of $n+1$ lengths. Continuity on the nonnegative orbits gives a strictly positive terminal entry at that mesh and parameter $a_n$. The nonnegative orbit at parameter $a_{n+1}$ for the same mesh ends at zero. Since decreasing the parameter increases every subsequent entry, $a_{n+1}>a_n$.

Consequently $\operatorname{val}(1,n+1)<\operatorname{val}(1,n)$ for $n\ge2$. The case $n=1$ follows from $\operatorname{val}(1,1)=1$ and $a_2>0$.
