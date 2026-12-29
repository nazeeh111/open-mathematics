# Exact local cost of the one-step comparison

For two choices the [limit calculation in Section 4](../nearby-law/nearby.pdf#page=12) shows that the weighted error sum below tends to $(B+C)/2$, where $B<0.065$ is the curvature and $C>0.3257$ is the limiting compensation at mean one. Thus for all sufficiently large horizons the transfer at the same optimizer is strict.

Keep $G(d)=c+\mathbb E(Y-d)^+$ and the compact Bellman values. Define $g_{t,j}=D_{t,j}-D_{t-1,j}$ for $t\ge1$, with $g_{t,0}=0$, and $d_{t,j}=D_{t,j}-D_{t,j-1}$ for $j>0$. Thus $g_{t,j}=G(d_{t-1,j})$. Choose an optimal quantile flow for the full program at a short optimizer. At a visited interior state with $t$ draws and $j$ slots set $\alpha_s=y_s/x_s$. Define the difference between $G$ at the new threshold and its supporting affine function at the old one:
$$e_s=G(d_{t,j})-G(d_{t-1,j})+\alpha_s(d_{t,j}-d_{t-1,j})\ge0.$$
Indeed the old Bellman threshold is $d_{t-1,j}$, and the interval of optimal acceptance probabilities there runs from $\Pr(Y>d_{t-1,j})$ to $\Pr(Y\ge d_{t-1,j})$. Hence $-\alpha_s$ is a subgradient of the convex function $G$.

Then the same-pair adjacent comparison is equivalent to
$$
\boxed{\displaystyle \sum_{s\ \mathrm{interior}} x_s(t-j)e_s\le (1-r)kG(0).}
$$
All terms on the left are nonnegative. The error is zero wherever the selected supporting line agrees with $G$ at the new threshold.

**Derivation.** Use vertex potential $H_{t,j}=(t-j)g_{t+1,j}$ at $0\le j\le t$. Set it to zero on exhausted and forced boundaries. After a rejection go to $(t-1,j)$ and after a selection to $(t-1,j-1)$. At an interior state subtract the average successor potential and the expected immediate quantity $(1-\alpha_s)g_{t,j}$ from $H_{t,j}$. The result is
$$
(t-j)\bigl[g_{t+1,j}-(1-\alpha_s)g_{t,j}-\alpha_s g_{t,j-1}\bigr]=(t-j)e_s,
$$
since $d_{t,j}-d_{t-1,j}=g_{t,j}-g_{t,j-1}$. Sum against the visiting masses. The potentials telescope, leaving
$$(n-k)G(d_{n,k})-\sum_{s\ \mathrm{live}}(x_s-y_s)G(d_{t-1,j})
 =\sum_{s\ \mathrm{interior}}x_s(t-j)e_s.$$
Forced live states contribute zero rejection mass. The [order-statistic measure identity](README.md#the-order-statistic-measures-at-a-compact-optimum) now gives the claimed equivalence. The telescoping calculation holds for any Bellman-optimal policy and its own flow; the value-specific right-hand bound comes from stationarity.

This isolates a potential obstacle to extending the comparison. Convexity gives a lower bound of zero on the accumulated errors. The conjectured direction through this particular optimizer needs an upper bound by the displayed compensation. If it holds, the disjointness of compact optimizers makes the optimized adjacent inequality strict.

The [Lean 4 replay](increment-lean/README.md) verifies the weighted algebraic identity and finite flow telescoping given the Bellman and boundary identities. Run `python3 increment-check.py` for exact finite-law fixtures with randomized ties. The [nearby-horizon estimate](nearby-horizons.md) bounds the sum and gives the sharp backward same-law order.
