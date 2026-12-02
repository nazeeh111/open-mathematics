# Thinning and recompaction can raise the ratio

With six slots, a compact law at horizon 11 has ratio in $(0.971979,0.971980)$. Retaining each draw with probability $11/12$, adding a draw, and recompacting at the new horizon's relevant Bellman thresholds produces a ratio in $(0.972139,0.972140)$. The increase exceeds $1/10000$. Both envelopes use only thresholds from reachable states where both actions matter. Run `python3 verify.py` in this directory to reproduce the comparison with exact rational arithmetic.

## The envelope on the reachable grid

A compact law has a bounded nonnegative body $Y$ and a nonnegative rare-tail mean $c$. Its call function at a finite threshold is $C(x)=\mathbb E(Y-x)_+ + c$. To realize a compact law as a limit of ordinary laws, keep the body with probability $1-\varepsilon$ and otherwise return $c/\varepsilon+\mathbb E Y$. At fixed horizon the online Bellman values tend to the values computed using $C$. The prophet's rare contribution tends to $nc$, since having one rare draw gives this limit and the event of multiple rare draws contributes $O(\varepsilon)$.

Let $V_{t,j}$ be the optimal online value on $t$ remaining draws with $j$ remaining slots. The Bellman update is
$$
V_{t+1,j}=V_{t,j}+C(V_{t,j}-V_{t,j-1}),
\qquad V_{0,j}=V_{t,0}=0.
$$
A state before a draw with $a$ previous acceptances and $b$ previous rejections has $n-a-b$ draws left and $k-a$ slots. If $a=k$, its value is zero. If $b=n-k$, an optimal policy takes all remaining draws, which uses only the mean $C(0)$. Hence the only call nodes required to preserve the online value are zero and
$$
V_{n-a-b-1,k-a}-V_{n-a-b-1,k-a-1},
\qquad 0\le a<k,\quad 0\le b<n-k.
$$
A backward induction on this reachable rectangle shows that matching the call values at these nodes preserves its Bellman values. Indeed, each action leads to another state in the rectangle or to a boundary with value determined by $C(0)$.

Sort the distinct nodes as $0=x_0<\cdots<x_d$ and let
$$
s_i=\frac{C(x_i)-C(x_{i+1})}{x_{i+1}-x_i}.
$$
Write $B_{n,k}(q)=\mathbb E\min(k,\operatorname{Bin}(n,q))$. The maximal prophet value consistent with these calls, in the compact closure, is
$$
\sum_{i=0}^{d-1}(x_{i+1}-x_i)B_{n,k}(s_i)+nC(x_d).
$$
The call differences fix the average survival on each finite interval. Since $B_{n,k}$ is concave, Jensen's inequality gives the upper bound on each interval and constant survival $s_i$ attains it. The residual contribution is at most $nC(x_d)$ because $B_{n,k}(q)\le nq$, and placing all residual mean in the rare component attains it in the closure. Thus the depicted envelope maximizes the prophet over these reachable-call constraints.

## Exact witness and scope

At $n=11,k=6$, start from a body with mass $4/13$ at zero and $9/13$ at one, and rare mean $3/10$. Short-horizon compaction gives the body
$$
\begin{array}{c|ccc}
\text{reward}&0&24066333/24134045&2193/1690\\
\text{mass}&4/13&3315273/4833869&406272/62840297
\end{array}
$$
with the same rare mean. Thin this compact law by multiplying the positive-reward masses and rare mean by $11/12$ and placing the freed probability at zero. At horizon 12, recompute the reachable nodes and form the maximal prophet envelope there. The verifier checks that both compactions preserve the respective online values and relevant threshold nodes, that the long online value is at most the short online value, and that the displayed strict ratio increase holds.

This example compares a particular compact short law with its prescribed long-horizon transform. It rules out a pointwise monotonicity argument based on this transform for all such laws. The worst-case ratios at the two horizons optimize over all admissible laws, so their order is unresolved by the example.
