# The limiting regret with a fixed number of rejections

Fix an integer $r\ge1$. Let $b_{N,r}$ be the supremal additive difference between the prophet and an optimal online policy with $r$ selections, over known iid laws on $[0,1]$ and horizon $N$. Let $\gamma_r$ be the corresponding supremum over finite-intensity Poisson processes of marks in $[0,1]$ on a time interval of length one. The online policy sees each arrival time and mark before choosing. The prophet selects the largest $r$ marks, taking all if there are fewer than $r$.

Then
$$
\lim_{N\to\infty} b_{N,r}=\gamma_r,\qquad
\lim_{N\to\infty} N[1-\operatorname{val}(N-r,N)]=\gamma_r .
$$
The Poisson supremum can be taken over finite sets of positive marks. A strict comparison $\gamma_{r+1}>\gamma_r$ implies $\operatorname{val}(k,k+r+1)<\operatorname{val}(k,k+r)$ for all sufficiently large $k$. The limit formula alone does not give this strict ordering.

## The sparse discrete approximation

Take a finite intensity measure $\nu$ on $[0,1]$ with total mass $\Lambda$ and first moment $W$. For $L\ge\Lambda$, let each of the $L$ discrete draws use the mark law $\nu/\Lambda$ with probability $\Lambda/L$ and otherwise return zero. When $\Lambda=0$ the law is identically zero. Write its vector of online values as $V_L$. The Bellman map is
$$
T_{h}(v)_j=v_j+h C(v_j-v_{j-1}),\qquad
C(x)=\int(a-x)^+\,d\nu(a),\quad h=1/L
$$
for $j>0$, and coordinate zero stays zero. The same map on arbitrary vectors is order-preserving and nonexpansive in supremum norm: if $h\Lambda\le1$, its outputs are convex combinations of $v_j$ and $\max(v_j,a+v_{j-1})$. Along the orbit from zero, the slot marginals $v_j-v_{j-1}$ are nonnegative, decrease weakly in $j$, and increase weakly with the number of steps. Indeed, when the marginals are ordered, the drifts $C(v_j-v_{j-1})$ are ordered in the opposite direction and therefore the marginals increase after an update. The inequality $h|C(x)-C(y)|\le |x-y|$ preserves the ordering in $j$, by bounding the new $(j+1)$st marginal by the old $j$th one. In particular every coordinate drift decreases over time and lies in $[0,W]$.

A block of fine steps from the fine orbit thus gives at most a single step of the same total length from its starting point. Order preservation then gives $V_{LM}\le V_L$ for integer refinements $M\ge1$. The [common-refinement proof](three-rejections/upper-instance/README.md#a-uniform-online-bound-by-common-refinement) also bounds the norm gap by $rW/L$: each block's local norm error is at most its step length times the sum of coordinate drift decreases over that block. Those decreases telescope, and nonexpansiveness propagates the sum.

For this fixed measure the discrete values tend to the Poisson online values. To see it by a coupling, split the unit interval into $L$ cells and retain only the first Poisson point in each nonempty cell. Its mark has law $\nu/\Lambda$, independently of its arrival time conditional on the cell being nonempty. The time within the cell supplies only independent randomization for the retained process, since there are no further retained arrivals there and future cells are independent. Thus its optimal value is the discrete Bellman value with a mark drawn at probability $1-e^{-\Lambda/L}$ in each cell.

The difference between this value and the full Poisson value is at most the expected number of dropped points. A policy for the full process can be run in the retained process by simulating points after each observed first arrival within that cell, independently with the Poisson rate and mark law. Count every simulated selection against the virtual capacity, and collect rewards only on actual retained points. This preserves feasibility and the joint law used by the simulated policy, and loses at most one per dropped point. Conversely a policy in the retained process can ignore the later points when run on the full process. The expected number dropped is
$$
L\left[\Lambda/L-(1-e^{-\Lambda/L})\right]\le \frac{\Lambda^2}{2L}.
$$
The same coupling and simulation argument compares the retained Bernoulli probability with $\Lambda/L$: the larger probability can generate the smaller by thinning, and an empty cell of the smaller can generate an extra virtual marked draw to realize the larger, losing at most the expected number of added draws. This difference is also at most $\Lambda^2/(2L)$. Hence the online value at horizon $L$ converges to the Poisson online value for $\nu$. Along the integer refinements of any $L$, the order comparison above shows that the Poisson online value is at most the corresponding $L$-step value.

Approximating each mark by rounding it down to a grid of spacing $\varepsilon$ changes the prophet and online values by at most $r\varepsilon$. To obtain the online lower bound after rounding, simulate the original mark conditionally on the rounded mark, independently at each point, and follow the original policy with the rounded rewards. Revealing the original marks can only help, which gives the other bound by running the rounded policy on the original observations. Marks rounded to zero can be dropped since their entire point process is independent of the positive rounded marks and can be simulated online as needed. Thus finite positive support suffices for the Poisson supremum. For an intensity measure finite on every $[\varepsilon,1]$, the values on those finite truncations have limits as $\varepsilon\downarrow0$. Truncations at different levels can be compared by simulating the omitted band independently, with loss at most $r\varepsilon$ for the cutoff $\varepsilon$. Taking those limits gives the same supremum.

## A uniform comparison of the prophet counts

For a horizon $N\ge2$ and a layer with hit probability $q$, let
$$
B=\mathbb E\min(r,\operatorname{Bin}(N,q)),\qquad
Q=\mathbb E\min(r,\operatorname{Pois}(Nq)).
$$
Then $0\le B-Q\le C_r/N$ uniformly in $q\in[0,1]$, where one may take $C_r=8e^{r-3}/(1-e^{-1})^2$.

Indeed, replace the $N$ independent Bernoulli$(q)$ counts one by one with independent Poisson$(q)$ counts. Condition on the sum $S$ of the other $N-1$ counts. For $S\ge r$, the change vanishes. For $S<r$, the Bernoulli contributes its full mean $q$. The expected decrease when replacing it is the Poisson overflow $\mathbb E(\operatorname{Pois}(q)-(r-S))^+$, which is nonnegative and at most $q-1+e^{-q}\le q^2/2$. For either type of count in $S$,
$$
\mathbb E e^{-S}\le e^{-c(N-1)q},\qquad c=1-e^{-1},
$$
by independence and the respective transforms $1-cq$ and $e^{-cq}$. Markov's inequality gives $\Pr(S<r)\le e^{r-1-c(N-1)q}$. Therefore
$$
0\le B-Q\le \frac{Nq^2}{2} e^{r-1-c(N-1)q}
\le \frac{C_r}{N},
$$
where the final bound uses $\sup_{x\ge0}x^2e^{-cx}=4/(c^2e^2)$ and $N/(N-1)^2\le4/N$.

## The two limits and eventual strict comparison

Given any $N$-draw iid law on $[0,1]$, choose $\nu$ to be $N$ times its mark distribution. The preceding refinement argument shows that the $N$-draw online value is at least the online value under this Poisson intensity. At every reward height the prophet differs by at most $C_r/N$ by the count estimate. Integrating over the height interval $[0,1]$ gives a bound uniform over laws and therefore
$$
b_{N,r}\le \gamma_r+C_r/N.
$$
Conversely, for each fixed finite measure $\nu$, its sparse laws are admissible for all sufficiently large $N$. Their online values converge by the cell coupling. Their prophet values converge by the same uniform estimate with $q=\nu((z,1])/N$ and integration over $z\in[0,1]$. Thus the limiting lower bound holds for the gap of every fixed $\nu$. Taking the supremum proves $\lim b_{N,r}=\gamma_r$ without an assumption that the supremum is attained.

For the near-capacity ratio, the [additive sandwich](README.md#more-than-one-forced-rejection) is
$$
b_{N,r}\le N[1-\operatorname{val}(N-r,N)]
\le \frac{N}{N-r}\bigl(b_{N-r,r}+r^2/N\bigr).
$$
For the lower bound, take any $Y$ on $[0,1]$ and let $X=1-Y$. A complete online policy that accepts $N-r$ draws of $X$ rejects exactly $r$, which is an online $r$-selection policy on $Y$. The accepted $X$ sum equals $\sum_i X_i-r$ plus the $Y$ reward at the rejected positions. The prophet has the same transformation. Thus the additive gaps agree and the prophet's reward on $X$ is at most $N$. If its mean is zero, $Y=1$ almost surely and the gap is zero. Otherwise $X$ is an admissible law, and normalizing it to unit mean, if desired, leaves its ratio unchanged. For the upper bound normalize $\mathbb E X=1$, use the first $N-r$ observations to optimize savings $(1-X)^+$ with capacity $r$, reject only positive-savings choices in that phase, and reject any remaining required draws among the reserved last $r$ observations of conditional mean one. The loss from reserving $r$ draws is at most $r^2/N$ in the expected top-$r$ savings, by viewing the omitted draws as an independent uniform subset and charging each top position only when omitted. The prophet benchmark is at least $N-r$. These bounds give the second limit.

Finally, for fixed $r$ the quantities $k[1-\operatorname{val}(k,k+r)]$ and $k[1-\operatorname{val}(k,k+r+1)]$ tend to $\gamma_r$ and $\gamma_{r+1}$ respectively, since the corresponding horizon factors are asymptotic to $k$. If the latter limit is strictly larger, the same strict ordering holds for all sufficiently large $k$. This is an eventual statement. A finite cutoff for a given pair requires explicit bounds separating its two additive constants.

## A bounded-intensity reduction and a converse error bound

Let $\gamma_{r,\Lambda}$ be the same Poisson supremum restricted to total intensity at most $\Lambda$. For $\Lambda>0$ and $0<\delta<1$,
$$
\gamma_r\le\gamma_{r,\Lambda}+r\delta+
 \mathbb E(r-\operatorname{Pois}(\Lambda\delta))^+.
$$
To see this, consider a process with total intensity greater than $\Lambda$. Choose a mark level $a$ such that the rate strictly above $a$ is at most $\Lambda$ and the rate at or above $a$ is at least $\Lambda$. The positive gains $(Y-a)^+$ then define a marked Poisson process of rate at most $\Lambda$. Write $P_a$ and $V_a(t)$ for its unit-time prophet and its time-$t$ online value. The original prophet is at most $ra+P_a$.

Run an optimal gain policy during the first $1-\delta$ units of time and select only positive-gain marks. During the remaining time fill unused slots at marks of value at least $a$. The number of such terminal marks stochastically dominates $\operatorname{Pois}(\Lambda\delta)$. The expected reward is therefore at least
$$
V_a(1-\delta)+ra-a\,\mathbb E(r-\operatorname{Pois}(\Lambda\delta))^+ .
$$
The value $V_a(t)$ is concave in $t$. For a uniform fine mesh, the discrete Bellman drifts decrease over time by the slot-marginal argument. This gives concave piecewise-linear time interpolation. The cell coupling proves convergence at rational times along meshes aligned with those times. The Poisson value is continuous in time since the gain from extending an interval by $h$ is bounded by the expected sum of all extra marks, at most $h$ times their total first moment. Thus the discrete concavity inequalities pass to all times. In particular $V_a(1-\delta)\ge(1-\delta)V_a(1)$ and $V_a(1)\le r$. Subtracting the original online lower bound from the prophet upper bound proves the stated reduction.

For $\Lambda\le N$, compare a rate-limited process with its $N$-draw sparse law. Letting the common refinement tend to infinity gives discrete online minus Poisson online at most $rW/N\le r\Lambda/N$. The discrete prophet is at least the Poisson prophet. Taking suprema gives
$$
\gamma_r\le b_{N,r}+r\Lambda/N+r\delta+
\mathbb E(r-\operatorname{Pois}(\Lambda\delta))^+ .
$$
For example, take $\Lambda=N^{2/3}$ and $\delta=N^{-1/3}$ for $N>1$. The right-side error is at most $2rN^{-1/3}$ plus a Poisson tail deficit at mean $N^{1/3}$ that decays exponentially up to a fixed polynomial factor. Together with the uniform capped-count bound this gives two-sided quantitative convergence for every fixed $r$.

## A logarithmic first-moment bound for near maximizers

For fixed $r$, the converse error improves to $O_r((1+\log N)/N)$. The following constants give a finite bound. Write $g=\gamma_r>0$ (positivity also follows from the [uniform additive lower bound](growing-rejections.md)). Choose $d\ge1$ so that $D=\mathbb E(r-\operatorname{Pois}(d))^+\le g/2$; this is possible since the lower Poisson tail tends to zero. Set $K=\max(d,4rd/g)$ and $A=\max(K,4/g)$. For integer $N>\max(A,r)$,
$$
 g-\frac{1+rA+rK(1+\log(N/A))}{N}
 \le b_{N,r}\le g+C_r/N.
$$

Choose any finite mark intensity with regret at least $g-1/N$ and set $\lambda(z)=\nu([z,1])$. For $0<z\le1$ with $\lambda(z)\ge d$, reserve the last $\delta=d/\lambda(z)$ time for filling unused slots at marks of value at least $z$. The policy and prophet comparisons above at threshold $z$ give
$$
 g-1/N \le P_z-V_z(1)+r\delta+zD
          \le (1-z)g+rd/\lambda(z)+zD .
$$
Indeed, the gains $(Y-z)^+$ are bounded by $1-z$, so scaling gives the last regret bound, with zero gain at $z=1$. The filling process includes ties at $z$, whereas earlier selections are made only for strictly positive gains. When $z\ge4/(gN)$, rearrangement yields $zg/4\le rd/\lambda(z)$. If $\lambda(z)<d$, the tail is already at most $d/z$. In either case $\lambda(z)\le K/z$ throughout this range.

Put $a=A/N$. Keeping all marks in $[a,1]$ gives total intensity at most $K/a\le N$ and first moment
$$
 W=a\lambda(a)+\int_a^1\lambda(z)\,dz
   \le K(1+\log(N/A)).
$$
Discarding smaller marks decreases the prophet by at most $ra$ pathwise. The original online policy can ignore the smaller marks and run the truncated policy, hence the truncated optimum is at most the original optimum. The truncated regret is therefore at least $g-1/N-ra$. The sparse discrete law at horizon $N$ has prophet value at least the truncated Poisson prophet value and online value at most the truncated online value plus $rW/N$, as proved above. This gives the finite bound.

The additive sandwich now yields, for each fixed $r$,
$$
 \operatorname{val}(k,k+r)=1-\frac{\gamma_r}{k}
                  +O_r\!\left(\frac{1+\log k}{k^2}\right).
$$
In detail, the scaled deficit $N[1-\operatorname{val}(N-r,N)]$ is bounded below by the displayed estimate for $b_{N,r}$ and above by $N(g+C_r/(N-r)+r^2/N)/(N-r)$. Taking $N=k+r$ gives the expansion. The leading term of the adjacent decrement is consequently $(\gamma_{r+1}-\gamma_r)/k$. The bound yields its eventual sign when this difference is nonzero. Determining that difference for arbitrary $r$ and covering the earlier finite horizons still require separate arguments.
