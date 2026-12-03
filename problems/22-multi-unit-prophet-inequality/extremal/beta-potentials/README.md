# A concave optimization on the finite Bellman rectangle

Let $1\le k<n$, $m=n-k$. Index states by the remaining selections $j$ and rejections $b$. Introduce real potentials $V_{j,b}$, a mean $\mu$, and the boundary data
$$
 V_{0,b}=0,\qquad V_{j,0}=j\mu,\qquad V_{k,m}=1 .
$$
For each interior cell ($1\le j\le k,\ 1\le b\le m$), set $h_{j,b}=V_{j,b}-V_{j,b-1}$ and $d_{j,b}=V_{j,b-1}-V_{j-1,b}$. Define
$$
 K_V(p)=\min\left(\mu,\min_{j,b}\{h_{j,b}+p d_{j,b}\}\right),\qquad
 F_n(V)=n\mathbb E K_V(U),\quad U\sim\operatorname{Beta}(k,m).
$$
The unrestricted finite-horizon ratio has the exact representation
$$
 \frac{1}{\operatorname{val}(k,n)}=\max_V F_n(V).
$$
The objective is concave in the $km$ free real coordinates (including $\mu$ and excluding the fixed root). One can impose $0\le\mu\le1/k$, $h_{j,b}\ge0$, $d_{j,b}\ge0$, $h_{j,b}+d_{j,b}\ge\mu$, or omit all these inequalities. A feasible potential for the constrained program gives an explicit compact law and an upper bound on the ratio. A supporting plane gives a lower bound. This uses the adversarial Bellman-potential viewpoint in the finite-type LP of [Jiang, Ma and Zhang, §2 and Appendix A](https://arxiv.org/html/2205.00588v5), together with the capped-binomial beta identity to eliminate the law.

## From an array to a law and back

Under the inequalities, $K_V$ is concave, nondecreasing and piecewise affine, with $K_V(1)=\mu$. Set the escaped mean to $c=K_V(0)$ and the decreasing body quantile $Q$ to its step derivative on $(0,1)$. Then $K_V(p)=c+\int_0^p Q(u)du$. Such a pair with $\mu>0$ is a limit of ordinary IID laws at every finite horizon [by the compact formulation](../../compact.md). Zero mean gives zero objective and can be discarded. The compact call at price $x$ is
$$
 G(x)=c+\mathbb E(Y-x)^+=\max_{0\le p\le1}(K_V(p)-px).
$$
Thus $G(d_{j,b})\le h_{j,b}$ at every cell. Writing $R,A$ for the reject and accept successor values, the Bellman update is $c+\mathbb E\max(R,Y+A)$ and is monotone in both variables. Starting from the boundary values gives true online reward at most $V_{k,m}=1$.

The compact prophet equals $n\mathbb E K_V(U)$. In fact $B_{n,k}(q)=n\mathbb E\min(q,U)$, by differentiating in $q$ and matching at zero. Integrating in reward height, interchanging the nonnegative integrals, and adding $nc$ proves the formula. Hence $F_n(V)\le1/\operatorname{val}(k,n)$.

Conversely scale the [compact optimizer](../uniqueness.md) to online reward one and take its true Bellman array. Nonnegative slot marginals give $d\ge0$. Its update gives $h=G(d)$, so $h\ge0$ and $h+d=c+\mathbb E\max(Y,d)\ge\mu$. The true integrated quantile lies below each of the displayed affine lines and below its mean. The envelope therefore gives at least the original prophet reward, proving equality in the maximum. The feasible set is compact: $h\ge0$ gives monotonicity in $b$, while $h+d\ge\mu$ gives $V_{j,b}\ge V_{j-1,b}+\mu$. Thus $0\le V_{j,b}\le1$ and $k\mu\le1$.

At this maximizing array all inequalities are strict. Each interior $d$ is positive, $h\ge c>0$ and the body has a zero atom, giving $h+d>\mu$. Waiting until the last $k$ observations receives all their body rewards and the compact bonus at every live visit, so $1\ge k\mu+(n-k)c>k\mu$. These facts follow from [short-horizon stationarity](../README.md). An interior maximum of a concave function on this affine space is a global maximum there: a larger value elsewhere would give an improvement arbitrarily near the interior point along a line segment. This proves the unconstrained version, in which an arbitrary trial array gives a lower bound on the optimal reciprocal even when its envelope fails to be a law.

The maximizing array is unique. For any feasible maximizer the generated law has online reward exactly one, since a smaller online reward at the same prophet would violate the defining infimum. Its true Bellman values are bounded by the potentials. The [optimal full flow](../README.md#zero-mass-is-determined-by-the-value) attains this pair and visits every interior cell with both actions having positive mass. Equality at the root propagates to both successors: evaluating the potential bound under that very policy gives the true value plus the nonnegative successor errors weighted by the probabilities of the actions. Thus every entry equals its true Bellman value. Uniqueness of the worst-case law up to scale, with the root normalization, fixes the maximizing array. Any other unrestricted maximizer would give a distinct feasible maximizer on the segment near this interior one.

## A transfer test using one more column

Let $V$ be a maximizing short array. At $N=n+1$, try an array equal to $aV$ on the old rectangle ($a\ge0$), with new column $w_1,\ldots,w_k$, $w_0=0$, $w_k=1$. The old root is now an interior variable. The new envelope is
$$
 K'(p)=\min\left(aK_V(p),\min_{1\le j\le k}
 \{w_j-(1-p)aV_{j,m}-p w_{j-1}\}\right).
$$
The integral is jointly concave in the $k$ free variables $a,w_1,\ldots,w_{k-1}$. For $U\sim\operatorname{Beta}(k,m)$ the beta density tilt gives the sufficient condition
$$
 \frac{N}{m}\mathbb E[(1-U)K'(U)]\ \ge\ \mathbb E K_V(U).
$$
Indeed the left side equals $(N/n)\mathbb E_{\operatorname{Beta}(k,m+1)}K'$. The unrestricted long program bounds that trial score even if the new column violates some linear inequalities. With the inequalities imposed, the array constructs a law directly. Its old potentials can be strict upper bounds after adding the new lines. The [fixed-call reduction](../atom-transfer/fixed-calls.md) imposes equality of the actual old calls. It remains open whether the displayed integral test always succeeds.

## Rational certificates for either sign

At a rational trial array, find the lower hull of the lines on $[0,1]$. On each active interval use its chosen line to dominate the minimum at every other array. The resulting linear functional $g\cdot W$ agrees with $F_n(V)$ at $V$ and bounds $F_n(W)$ above globally. Its coefficients require only beta interval masses and first moments. The beta CDF is $\Pr(\operatorname{Bin}(k+m-1,p)\ge k)$ at endpoint $p$, and the first moment integral uses $k/(k+m)$ times the CDF difference for $\operatorname{Beta}(k+1,m)$. Thus rational inputs require only rational arithmetic.

For the constrained feasible set write the homogeneous linear inequalities as $AW\le0$ and take any nonnegative rational multipliers $y$. Put $z=g-A^\top y$. With the root fixed at one and other coordinates in $[0,M_i]$, one obtains $F_n(W)\le z_{\rm root}+\sum_{i\ne\rm root}M_i\max(0,z_i)$. A feasible rational trial of positive objective supplies the opposite bound. Inverting the two bounds encloses the exact worst-case ratio, including all laws. Run the [Python standard-library verifier](verify.py) on the [stored arrays](examples.json) using `python3 verify.py examples.json`.

The stored arrays certify $\operatorname{val}(2,17)-\operatorname{val}(2,18)\ge0.0003188318$. The exact rational bounds are rounded outward for display. A separate reviewer integrated over all pairwise line intersections, including inactive intersections, and recovered the same rational supporting values at both horizons. The [Lean certificate](lean/README.md) proves the finite supporting-row and multiplier bounds; the beta integration and Bellman reduction are in the written proof.

A different use of the same beta integral is to [transport the law between horizons](transport.md) while keeping the prophet reward exactly fixed. It proves a pointwise comparison for one choice. An explicit ordinary two-choice law shows why that transfer needs an additional argument at larger capacities.

The [occupancy dual](occupancy.md) characterizes the value by allocating beta mass to a randomly visited live decision. [Deleting a uniform rejection](deletion-window.md) gives an interval outside which the shorter policy already attains the desired coverage. The [quadrature bounds](uniform-quadrature.md) give a pair of rational linear programs with a horizon-uniform integration error at fixed capacity. Two [longer-horizon certificates](long-range/README.md) verify strict decrease for the exact infima.

An [independent beta multiplier on layer odds](odds-transport/README.md) preserves normalized prophet excess exactly. Its online ratio can rise across a [range of growing horizons and capacities](odds-transport/asymptotic.md).
