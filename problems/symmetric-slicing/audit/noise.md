# A failed comparison along a Gaussian channel

The entropy gap has two integral representations. One uses a matched estimator, the other a mismatched estimator evaluated at the origin. Comparing derivatives at each signal strength would be a direct route to sharp slicing. The same family of symmetric convex bodies defeats both comparisons.

## The obstruction

Let $X_K$ be uniform on a convex body $K=-K$ in dimension $d$, with covariance $I$. Put $Y_K(s)=\sqrt{s}X_K+G$ for independent standard normal $G$. Write $D$ for relative entropy, in nats. Set

$$
 A_K(s)=\frac{h(Y_K(s))-h(G)}d,\qquad
 B_K(s)=\frac{D(G\Vert Y_K(s))}d.
$$

The benchmarks are $Q_d=[-\sqrt{3},\sqrt{3}]^d$ and the isotropic cross-polytope
$P_d=\{x:\sum_i |x_i|\le\sqrt{(d+1)(d+2)/2}\}$. Direct simplex integration verifies the covariance. Write $\Delta A=A_{P_d}-A_{Q_d}$, and similarly for $B$.

**Proposition.** For all sufficiently large $d$, both $\Delta A$ and $\Delta B$ strictly decrease **between the two endpoints** $s_1=1/3$ and $s_2=12/25$. That is, $\Delta A(s_2)<\Delta A(s_1)$ and $\Delta B(s_2)<\Delta B(s_1)$. In particular no fixed convex combination of the two gaps is nondecreasing on the entire positive axis for every input body.

The endpoint comparison does not specify the derivative at any common point. It gives no counterexample to slicing.

## Why compare these functions?

Write $m_s(y)=\mathbb E[X_K\mid Y_K(s)=y]$. The Gaussian channel identities give

$$
 2d A'_K(s)=\mathbb E|X_K-m_s(Y_K(s))|^2,\qquad
 2d B'_K(s)=\mathbb E|m_s(G)|^2 .
$$

For the first identity see [Guo, Shamai and Verdú](https://arxiv.org/abs/cs/0412108). The second is the zero-input case of the [mismatched estimation identity](https://doi.org/10.1109/TIT.2010.2050800). To check it directly, the output density relative to the standard normal is
$q_s(y)=\mathbb E e^{\sqrt{s}\langle y,X_K\rangle-s|X_K|^2/2}$.
Differentiate $-\mathbb E\log q_s(G)$, use Gaussian integration by parts on $G\cdot m_s(G)$ and use $\nabla m_s(y)=\sqrt{s}\operatorname{Cov}(X_K\mid Y_K(s)=y)$. Bounded support justifies these steps.

Both functions vanish at zero. For fixed $d$ and $s\to\infty$, either function minus $\frac12\log s$ tends to
$\log|K|/d-\frac12\log(2\pi e)$.
For $A$ this follows by rescaling the density and smoothing the uniform law by a Gaussian of variance $1/s$. Convergence holds off the boundary, with a uniform bound and Gaussian tails outside a fixed ball for $s\ge1$, which also give entropy convergence. For $B$ use
$s^{d/2}p_{Y_K(s)}(y)=|K|^{-1}\Pr(y-G\in\sqrt{s}K)$.
The probability tends to one and for $s\ge1$ is at least $c_K e^{-C_K|y|^2}$ by an interior ball. Consequently either integral of the derivative difference to infinity recovers the same normalized log volume ratio. An integrand of fixed sign would have been sufficient.

## Two scalar limits

Fix either endpoint $s$ and let $\phi$ denote the standard normal density on the line. All expectations in the next displays are against $\phi$. Use $a=\sqrt{3s}$ and $b=\sqrt{s/2}$, and define

$$
 Q(x)=\tfrac12\int_{-1}^1 e^{axv-a^2v^2/2}\,dv,\qquad
 R(t,x)=\tfrac12\int_{\mathbb R} e^{-t|u|+bxu-b^2u^2/2}\,du.
$$

The quantities below are limits as dimension increases. The functions $Q$ and $R$ depend on $s$.

$$
 \lim \Delta A(s)
    =\mathbb E[Q\log Q-R(1,\cdot)\log R(1,\cdot)],\qquad
 \lim \Delta B(s)
    =\mathbb E\log Q-\min_{t\ge0} F(t),\qquad
 F(t)=t-1+\mathbb E\log R(t,\cdot).
$$

For the first limit set $u=\sqrt{2}X_{P_d}$ and $r_d=\sqrt{(d+1)(d+2)}$. This vector is uniform on the ball of radius $r_d$ in the sum of absolute values. Its relative entropy to the product of $d$ densities $e^{-|u_i|}/2$ is

$$
 \log(d!)-d\log r_d+d\,r_d/(d+1)=O(\log d).
$$

Indeed its mean sum of absolute values is $d\,r_d/(d+1)$. Processing by the channel preserves this upper bound. The single-coordinate density before the channel is $\frac{d}{2r_d}(1-|u_1|/r_d)_+^{d-1}$, so it converges to the two-sided exponential with uniformly bounded fourth moment. The output cross-entropy per coordinate against the product of $\phi R(1,\cdot)$ therefore converges to its scalar entropy, since the log density has at most quadratic growth. This proves convergence of the entropy per coordinate. Subtract the cube output, using equal variances to cancel the normal log density.

For the second limit consider an infinite sequence $x_i$ of independent standard normals. In the formula for the cross-polytope $q_s(x)$ the integral over $\sum |u_i|\le r_d$ has product reference measure $\prod_i du_i/2$ and prefactor $d!/r_d^d$. Its log prefactor divided by $d$ tends to $-1$. Inserting the tilt $e^{-t\sum |u_i|}$ and bounding the compensation by $e^{tr_d}$ gives $\limsup d^{-1}\log q_s\le F(t)$ almost surely for each fixed $t$.

Under the product of the tilted and normalized one-dimensional laws, the sum of the absolute values divided by $d$ converges in conditional probability to
$\mu(t)=1-F'(t)$. The conditional means obey the strong law. The conditional variances are bounded by $1/b^2$. Indeed for $W=bu$, the one-dimensional tilted potential has curvature at least one, implying $\operatorname{Var}W\le1$. This also follows by integrating $(W-\mathbb EW)$ against the derivative of the potential and using monotonicity of the derivative after subtracting $W$. The absolute value is 1-Lipschitz. The mean of $W$ is zero at $x=0$ and has derivative $\operatorname{Var}W$ in $x$, so $\mathbb E[|W|\mid x]\le 1+|x|$. This bound gives the needed integrability and justifies differentiation.

The continuous function $\mu$ decreases strictly from $2/(b\sqrt{\pi})>1$ to zero by differentiation in the tilt and dominated convergence. Thus $F$ has a unique minimizer $t_*>0$. For fixed $t>t_*$ restrict the integral to within $\epsilon$ of $\mu(t)$ in the average absolute value, with $\mu(t)+\epsilon<1$. This event has conditional probability tending to one, and the compensation is at least $e^{td(\mu(t)-\epsilon)}$. Let $\epsilon$ tend to zero and $t$ decrease to $t_*$ through countably many choices. This proves the matching lower limit. Finally
$-s/2\le d^{-1}\log q_s(x)\le |x|^2/(2d)$ by Jensen and completing the square, so convergence also holds in expectation.

## Checking the two strict signs

The [integer interval calculation](../experiments/area.py) gives the following enclosures in units of $10^{-9}$. The third column is a trial value $T=\mathbb E\log Q-F(t)$. The choices of $t$ in the two rows are $0.933233$ and $0.8832505$ exactly.

| $s$ | Limit of $\Delta A$ | $T$ | $F'(t)$ |
| --- | ---: | ---: | ---: |
| $1/3$ | $[-473423,-473421]$ | $[46198,46199]$ | $[-155,-153]$ |
| $12/25$ | $[-1120667,-1120666]$ | $[39553,39554]$ | $[3,4]$ |

In the first row $\lim\Delta B\ge T$. In the second, convexity and $t_*\ge0$ imply $\lim\Delta B\le T+tF'(t)$. Thus the upper bound $39558$ in the second row is strictly below $46198$ in the first. Both strict signs pass to all sufficiently large finite dimensions. The proof gives no numerical threshold.

## Error bounds for the certificate

**Outer integral.** We use the whole-line trapezoidal rule with spacing $h=1/6$ up to $|x|=24$ and full weight at the two outer nodes. To justify this rule, write $Z$ for $Q$ or $R$ at the indicated tilts, including $t=1$. For $z=x+iy$ with $|y|\le1$, the ratio $Z(z)/Z(x)$ is the characteristic function at $y$ of the scalar tilted $W$ (for $Q$, $W=av$). Its variance is at most one by the same curvature argument, with a nonpositive endpoint correction to the integrated variance bound for $Q$. Its mean has magnitude at most $|x|$. Centering the characteristic function makes its real part at least $1-y^2/2$. Thus there is an analytic log with

$$
 |\log Z(z)|\le |\log Z(x)|+|x|+\pi/2+\log2,\qquad
 |1+\partial_t\log R(t,z)|\le1+2(1+|x|)/b .
$$

For real $x$, $1/4\le Z(x)\le2e^{x^2/2}$, by integrating on the unit interval with the hyperbolic cosine for the lower bound and completing the square for the upper one. On the two edges of the strip the absolute value of the normal density is $e^{1/2}\phi(x)$. Also $|Z(z)|\le Z(x)$. Each of the three integrands with its normal density has integral of the absolute value at most $200$ on each edge. For the first integrand use that $\phi Q$ and $\phi R(1,\cdot)$ are probability densities of second moment $1+s$.

For completeness, shifting the Fourier integral to the two edges bounds the transform at angular frequency $\xi$ by $200 e^{-|\xi|}$. The density bounds below justify the shifts. Periodize at step $h$. The Fourier series is absolutely convergent and its nonzero terms give total trapezoidal error at most $400/(e^{2\pi/h}-1)<10^{-12}$. On $|x|\ge24$, $\phi(x)R(1,x)\le e^{1/(2b^2)-|x|/b}/(2b)\le30e^{-2|x|}$ by convolution. The cube bound $\phi Q\le e^{-2|x|}$ follows from $a\le6/5$. These bounds and the displayed log estimates dominate each weighted integrand, throughout the strip, by $200(1+x^2)e^{-2|x|}$ there. The omitted real nodes thus contribute at most $400\int_{24}^\infty (1+x^2)e^{-2x}dx<10^{-12}$. The verifier allows $10^{-10}$ per integral.

**Node values.** Write $J(u)=\int_0^\infty e^{-uv-v^2/2}\,dv$. Then

$$
 Q(x)=\frac{e^{ax-a^2/2}J(x-a)-e^{-ax-a^2/2}J(x+a)}{2a},\qquad
 R(t,x)=\frac{J(t/b-x)+J(t/b+x)}{2b},\quad J'(u)=uJ(u)-1.
$$

For $u\ge2$ use $J(u)=1/(u+r_1)$ with $r_k=k/(u+r_{k+1})$. These ratios are successive moments with the same integrand, by integration by parts. Start with $0\le r_{181}\le181/2$. For $u\le-2$ use $J(u)+J(-u)=\sqrt{2\pi}\,e^{u^2/2}$. Otherwise the program verifies $|u|\le3$ and uses $J(u)=e^{u^2/2}(\sqrt{\pi/2}-\int_0^u e^{-v^2/2}\,dv)$ with 80 integrated Taylor terms and a bound from the first omitted term.

All arithmetic rounds outwards to multiples of $10^{-180}$. The program bounds $\pi$ by the alternating Machin series, takes integer square roots, reduces exponential arguments to $[0,1]$ with a degree-48 series and geometric remainder, and obtains logarithms by powers of two and 55 terms of the odd series for twice the inverse hyperbolic tangent. Its logarithm check requires a series argument of magnitude at most $1/2$. This certificate concerns the two comparisons in the table. It gives no general sign for the limiting entropy gap.
