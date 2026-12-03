# The unique limiting adversary and its adjacent-horizon test

Fix $1\le k<n$ and let $r=\operatorname{val}(k,n)$. The [compact worst-case pair](../compact.md) is **unique up to common positive scaling**. Moreover, for every sequence of ordinary laws of mean one whose ratios tend to $r$, the body converges weakly to the same law $Y$. The escaped mean is $c=1-\mathbb EY>0$. At each other fixed horizon and capacity the ratios along that sequence converge to the ratio of this same pair. Thus selecting a different short minimizing sequence cannot change the sign of its limiting one-step test.

## Contact probabilities from one optimal policy

Fix one optimal full quantile flow with state-visiting and selecting masses $x_s,y_s$. Its coverage and the prophet's coverage are
$$
 A(q)=\sum_s\min(qx_s,y_s),\qquad B(q)=\mathbb E\min(k,\operatorname{Bin}(n,q)).
$$
They satisfy $A\ge rB$. The [live mass identity](README.md) gives $\sum_{s\,\mathrm{live}}x_s=rn$ for this flow: a full optimum is feasible in the ordered-cut program since each cut dominates the sum of the minima, and the values coincide. Write $t_s=y_s/x_s$ on visited states.

The contacts of $A$ with $rB$ consist of $0$ and finitely many interior points $0<q_1<\cdots<q_h<1$. Indeed $B$ is strictly concave on $(0,1)$, by $B'(q)=n\Pr(\operatorname{Bin}(n-1,q)<k)$. Between cutoffs $A$ is affine. Two zeros of its nonnegative slack on the closure of a single affine segment would force strictly negative slack between them. No interior downward kink can be a zero either: the left derivative at a minimum must be nonpositive, the right derivative nonnegative. At 1 the slack is $k(1-r)>0$. In particular, each interval $J_i=(q_{i-1},q_i)$, with $q_0=0$, contains a cutoff $t_s$ of a visited interior state.

For any attaining compact pair, write $f$ for its decreasing upper quantile and $S_Y(z)=\Pr(Y>z)$. Implement the flow by taking the top $t_s$ quantiles at each state, with randomized ties. Its expected body reward is $\int_0^\infty A(S_Y(z))\,dz$ and adding the compact bonus at each live visit contributes $rnc$. Bellman optimality bounds this total from above by $D_{n,k}$. Meanwhile $P_{n,k}(Y)=\int_0^\infty B(S_Y(z))\,dz$. Since $D_{n,k}=r(P_{n,k}(Y)+nc)$, both inequalities are equalities. Hence $S_Y(z)$ belongs to the contact set for almost every $z>0$. The body is nonzero at an optimum, so $h\ge1$. By monotonicity of survival (or the layer representation of $f$), $f$ is constant on each $J_i$ and vanishes on $(q_h,1)$. Extra contacts may give adjacent bins of the same height.

The policy is Bellman-optimal at every visited state, since all local Bellman losses are nonnegative and their sum vanishes. For any cutoff $t_s$ strictly inside $J_i$, positive mass of the corresponding plateau is both accepted and rejected. Its height therefore equals $d_{u-1,j}=D_{u-1,j}-D_{u-1,j-1}$ when the state has $u$ draws and $j$ slots remaining. This identifies each bin height with a marginal value computed from the same body.

## Reconstruction by contraction

Scale the escaped mean to one, possible by [ordinary nonattainment](README.md). In each $J_i$ choose one of the cutoffs just identified. For a vector of nonnegative heights $b$, give the input random variable height $b_i$ on $J_i$ and zero on the tail $(q_h,1)$ of a uniform draw. Compute its compact Bellman marginals with escaped mean one. Return the marginal at the chosen state for each bin. This defines a map $K$ on the nonnegative orthant. Computing these marginal values needs only the input law, so even a trial vector whose heights are unordered is allowed.

With $d_{0,j}=0$, the marginal update at $j=1$ is $1+\mathbb E\max(Y,d_{t,1})$. For $j>1$ it is
$$
 d_{t+1,j}=\mathbb E\min\{d_{t,j-1},\max(Y,d_{t,j})\}.
$$
Subtract the adjacent Bellman recursions to obtain this formula using the [slot ordering](README.md). The clamp is 1-Lipschitz in the maximum norm on all its inputs. Couple two input vectors on the same uniform draws, let $L$ be their maximum-norm distance, and let $z_0=1-q_h>0$. If the marginal distances at time $t$ are bounded by $e_t\le L$, then on the common zero tail the new integrand distance is bounded by $e_t$ (both return their lower threshold). Elsewhere it is bounded by $L$. The added constant at $j=1$ cancels. Starting at $e_0=0$ gives $e_t\le(1-z_0^t)L$. Every chosen marginal has $t\le n-1$, hence
$$
 \|K(b)-K(b')\|_\infty\le(1-z_0^{n-1})\|b-b'\|_\infty .
$$
Each attaining pair at this scale supplies a fixed point. The strict contraction gives uniqueness and geometric reconstruction by iteration from zero. The normalization $\mathbb EY+c=1$ uniquely fixes the common scale. The argument does not require distinct state thresholds or uniqueness of the optimal flow.

## Convergence of arbitrary minimizing sequences

Let $X_i$ be any sequence of mean-one laws approaching the short infimum. Markov's inequality gives tightness. Along a weakly convergent subsequence write $Y$ for the limiting random variable; its mean is at most one. Put $c=1-\mathbb EY$. For each finite threshold $d\ge0$,
$$
 \mathbb E(X_i-d)^+=1-\mathbb E\min(X_i,d)\longrightarrow c+\mathbb E(Y-d)^+ .
$$
This passes through every fixed Bellman recursion, using the uniform Lipschitz bound in $d$. At any fixed horizon $N$ with capacity $1\le j<N$, the expected top sum equals $N$ minus the expected sum of the bottom $N-j$ observations. That bottom sum is bounded by $(N-j)$ times the $(j+1)$st largest draw, whose tail above $t$ is at most $\binom{N}{j+1}t^{-j-1}$ by independence and Markov. Thus the bottom sums are uniformly integrable, and their expectations converge by weak convergence of the product laws and continuity of the bottom sum. The top sum consequently tends to $P_{N,j}(Y)+Nc$. For $j=N$ this holds directly by the mean identity.

At the short horizon these limits give exactly ratio $r$, with positive denominator. The contact and equality argument above applies directly to this finite-mean body, even before a finite support has been proved. It forces $f$ to be constant on the finitely many positive-length bins and zero on their tail, giving bounded finite support. If $c=0$ the ordinary law would attain $r$, which is impossible. With $c>0$ the same fixed-point proof identifies the normalized pair. Since every converging subsequence has the same limit, tightness gives convergence along the whole sequence, including the stated reward limits at other fixed horizons. Weak convergence allows the positive escaped mean.

The remaining short-optimizer test compares the two increments at this unique pair by [the one-step formula](increment.md). A positive increment in its ratio would rule out that transfer but would still allow improvement after optimizing the law at the longer horizon.

In fact, for any different horizon $m>k$ at the same capacity, the limiting ratio there is **strictly above** $\operatorname{val}(k,m)$. Otherwise the pair would minimize both horizons. The [maximum-atom identity](README.md) makes this impossible: its maximum body atom would equal both $D_{n-k,1}$ and $D_{m-k,1}$, which are distinct since their increments are at least $c>0$. Consequently there is an $\varepsilon>0$ (depending on $k,n,m$) for which no ordinary law is within $\varepsilon$ of the two infima simultaneously. If no such $\varepsilon$ existed, mean normalization would give a sequence approaching both and contradict the strict limiting separation.
