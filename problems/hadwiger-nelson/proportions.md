# What nearby colour proportions forbid

Sample an isometric image of a fixed finite point configuration. A kernel is a probability distribution on its labelled points, and its colour vector records the mass assigned to each of the six colours. All calculations below use independent draws **with replacement** from the indicated kernels, conditional on the same placement and colouring.

For any colouring, including a nonmeasurable one, work with a positive normalized invariant mean on the group of orientation-preserving Euclidean motions taken with the discrete topology. Such a mean exists since the translation group and its rotation quotient are abelian. A pair of points at distance $r$ has a well-defined mean agreement $p(r)$ independent of the pair by transitivity and right invariance. Equivalently use the invariant probability on the orbit closure of the labelling in the compact product of finite discrete spaces. Only finite sums are needed. With kernels $P,Q$ define
$$
 [P,Q]=\sum_{x,y}P(x)Q(y)p(|x-y|).
$$
This is the mean dot product of the two colour vectors. Continuous probability kernels used below stand for limits of finite tests on a specified Borel candidate $p$. To justify them exactly, use independent empirical samples for the base kernels, translating the same sample at each occurrence. In the expectation of any quadratic term, index coincidences within a sample have weight at most $1/n$ and all other terms have the product-kernel expectation. Let $n$ tend to infinity. There is no integration of an arbitrary colouring with respect to plane area.

## The proposed inequality, sharpened

Write $v,w$ for the two probability vectors and let $d_i=v_i+2w_i-1/2$. Then
$$
 \|v\|^2\le\tfrac12+\tfrac53\|d\|^2\le\tfrac12+2\|d\|^2.
$$
If every entry is at most $1/2$, sum $v_i^2\le v_i/2$. Otherwise fix $v_i>1/2$. The other entries have total $1-v_i$, so
$$
 \|v\|^2-\tfrac12\le v_i^2+(1-v_i)^2-\tfrac12
 =2(v_i-\tfrac12)^2\le2d_i^2.
$$
Since $\sum d_j=0$, Cauchy–Schwarz on the other five entries gives $d_i^2\le5\|d\|^2/6$. Equality for the sharper coefficient occurs for a pure colour and the uniform law on the other five. This proves optimality among all probability vectors. See [Lean proof](lean/Proportions.lean).

Put $A=[P,P]$, $B=[P,Q]$, $C=[Q,Q]$. The average of $\|d\|^2$ is $D=A+4B+4C-3/2$. The two tests are
$$
 A\le\tfrac12+2D,\qquad A+10B+10C\ge3.
$$
Take $P$ uniform on the regular 24-gon of radius $1/100$ centred at zero, with a vertex on the positive first axis. Use its convolution with the uniform unit compass octagon for $Q$. For
$$
 p(r)=(1+cJ_0(\kappa r)+(5-c)(1-1000r)_+^2)/6,
 \quad c=-1/J_0(\kappa),
$$
where $\kappa$ is the first positive zero of $J_1$, the value at one is zero by substitution. [Integer interval arithmetic](checks/compass.py) gives
$$
 A-\tfrac12-2D>0.013876370205094,\qquad
 3-A-10B-10C>0.041759216912119.
$$
Here and below any endpoints rounded outward can be weakened by one unit in the last printed place. The strict bounds also follow by checking the unrounded integer endpoints. [Full enclosures](checks/compass.json).

For clarity on root isolation, use $t=\kappa^2/4$ and $F_m(t)=\sum_{j\ge0}(-t)^j/(j!(j+m)!)$. Thus $F_0(t)=J_0(2\sqrt t)$, $F_1(t)=J_1(2\sqrt t)/\sqrt t$ for $t>0$, and $F_1'=-F_2$. On $[0,4]$, $F_2$ is bounded below by the alternating cubic $1/2-t/6+t^2/48-t^3/720$, decreasing to $7/90$. Bisection from opposite endpoint signs therefore locates the first root. All series calls are on $[0,16]$ with decreasing absolute terms from index four onwards. The checker uses the next term to bound the tail.

## A family with arbitrarily many kernels

Let $m$ be the number of kernels and $k_j$ any positive integers. Their colour vectors $v_j$ obey
$$
 \left\|\sum_j k_jv_j\right\|^2-\sum_j k_j\|v_j\|^2
 \ \ge\ 2\sum_jk_j-6-m. \tag{1}
$$
The choice $(2,5)$ gives twice the sharper test above.

To see this, take a nonnegative row $x$ with integer sum $k>0$. Let $b$ be the number of entries above one and $\delta$ the sum of their excesses. Then $b\le k-1$. The remaining entries $y$ are in $[0,1]$ and sum to $k-b-\delta$. They satisfy $\sum y(1-y)\ge\delta(1-\delta)$. This is immediate if $\delta\ge1$. For $0\le\delta<1$, holding the sum fixed and moving two fractional entries to an endpoint without increasing the concave sum leaves at most one fractional entry. This gives the bound, including $\delta=0$. Thus
$$
 \sum_i x_i^2-k\le\sum_i(x_i-1)_+^2+\delta^2
 \le k\sum_i(x_i-1)_+^2.
$$
Apply this to each $x_j=k_jv_j$. In a column of sum $s$, the sum of squared excesses is at most $(s-1)^2$, since the sum of positive excesses is at most $(s-1)_+$. Summing and expanding proves (1).

The search replaces every dot product by a kernel average. For a fixed matrix of observed averages it varies the kernels using quadratic minimization along line segments towards individual rings, and varies $k$ by enumeration. This is a separation heuristic. It has no completeness guarantee.

## A translated test

The two-sample test lets a candidate change its constant term and restore equality. Instead compare three copies of the same samples with centres separated by a fixed step. Let $a,b,c$ denote one colour's proportions in the left, middle and right primary samples. Let $p_-,p_0,p_+$ denote the corresponding companion proportions multiplied by $\lambda\ge0$. Put $s_-=a+p_-$, $s_0=b+p_0$, $s_+=c+p_+$. For $\epsilon>0$,
$$
 (b-a)(c-b)\le b p_0+\frac{\epsilon}{2}((b-a)^2+(c-b)^2)
 +\frac{(s_0-s_-)^2+(s_+-s_0)^2}{2\epsilon}. \tag{2}
$$
Indeed for $a\le b$ the left side is at most $(b-a)(s_+-s_0)+b p_0$ by nonnegativity. Apply Young's inequality. For $c\le b$ reverse the order. If $b$ is smallest the left side is nonpositive. The [Lean proof](lean/PathCut.lean) verifies the value $\epsilon=1/4$ used in the certificate.

For a kernel $P$ write $P_h$ for its translate by $h$, and $D_P(h)=[P,P]-[P,P_h]$. Extend brackets bilinearly to finite measures. With primary kernel $P$, companion $Q$, and $R=P+\lambda Q$, summation and averaging give
$$
 0\le \lambda[P,Q]+2\epsilon D_P(h)+2D_R(h)/\epsilon
 +[P,P]-2[P,P_h]+[P,P_{2h}]. \tag{3}
$$
The reason this helps is that a frequency where the smoothed sum $R$ barely varies cannot support a large simultaneous rise in the three primary values when $[P,Q]$ is small.

## Exclusion of a frequency band

**Theorem.** No six-colour agreement function with $p(1)=0$ has the form
$$
 p(r)=a+\int_{13/4}^{9/2}J_0(tr)\,d\mu(t)+u(r)
$$
where $a\ge1/6$, $\mu$ is a finite nonnegative measure of mass $b$, and the Borel function $u$ satisfies $0\le u(r)\le u(0)=1-a-b$, with $u(r)=0$ for $r>1/1000$. The normalization includes the earlier candidate.

Take $P$ uniform on the disk of radius $1/32$ and $Q$ uniform on the unit circumference. Use $|h|=1/5$, $\lambda=5/2$ and $\epsilon=1/4$. Subtract $\lambda p(1)=0$ from the right side of (3). This cancels the constant. For one Bessel mode put
$$
 f=2J_1(t/32)/(t/32),\quad g=J_0(t),\quad j=J_0(t/5),\quad j_2=J_0(2t/5).
$$
The primary and companion averages of a plane wave of wave number $t$ multiply it by $f$ and $g$. Indeed angular integration gives $J_0$ and disk integration gives $2J_1(z)/z$, also by integrating the series termwise. Averaging the direction of that plane wave shows the contribution of one unit of mass to the adjusted expression is
$$
 \tfrac52 (f-1)g+\big(\tfrac12 f^2+8(f+\tfrac52 g)^2\big)(1-j)
   + f^2(1-2j+j_2).
$$
[The interval checker](checks/band.py) covers the whole band with 4,096 rational intervals. It verifies $g\ge-1/2$ and that the expression is at most $-0.06$. Hence $b\ge2a\ge1/3$ by the unit equation and $u(0)\le1/2$.

For the contribution of $u$, all unsubscripted primary–companion terms vanish by separation. So does the primary term at shift $2h$. Drop the terms with negative coefficients. For two independent disk samples the chance of separation at most $1/1000$ is bounded by the area ratio $(32/1000)^2$. For two independent circumference samples it is at most $1/2000$ by the chord formula and concavity of sine on $[0,\pi/2]$. Thus the entire adjusted expression is at most
$$
 -0.06/3+\tfrac12\big(\tfrac{19}2(32/1000)^2+50/2000\big)
 =-0.002636<0.
$$
This contradicts (3). The proof also works for a discontinuity at zero. It gives no bound on the effect of arbitrary additional frequencies. [Certificate](checks/band.json).
