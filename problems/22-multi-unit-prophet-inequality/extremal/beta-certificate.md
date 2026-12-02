# A local certificate of global optimality

Let $m=n-k>0$, and let $U$ have the beta density $u^{k-1}(1-u)^{m-1}/\mathrm B(k,m)$ on $(0,1)$. Differentiation gives
$$ B_n(q)=n\mathbb E\min(q,U) $$
because both sides vanish at zero and their derivatives equal $n\Pr(\operatorname{Bin}(n-1,q)<k)$. This identity converts the whole continuum of layer constraints into tests within the quantile bins of a candidate compact body.

Take a finite nonnegative body $Y$ having an atom at zero, at least one positive atom, and an escaped mean $c>0$. Let $f$ be the decreasing upper quantile function of $Y$. For each support point $a$, let $I_a=(\Pr(Y>a),\Pr(Y\ge a))$, ignoring endpoints of beta measure zero. Compute the compact Bellman thresholds $d_s$. Take a feasible full-capacity flow and let $t_s=y_s/x_s$ for each visited live state. Interpret this as the actual policy accepting a uniform upper quantile at most $t_s$. Set $r>0$. The following conditions together are sufficient for the true worst-case value to equal $r$:

1. Each visited live threshold is a body atom. At $d_s=a>0$ use $t_s\in\overline{I_a}$; at zero use $t_s=1$.
2. For each atom $a$, $\sum_{d_s=a}x_s=rn\Pr(U\in I_a)$. For positive $a$ also require $\sum_{d_s=a}x_s t_s=rn\mathbb E[U\mathbf1_{U\in I_a}]$.
3. At every positive atom, for $z\in I_a$, require
$$
\sum_{d_s=a} x_s\min(z,t_s)\ \ge\ rn\mathbb E[\min(z,U)\mathbf1_{U\in I_a}].
$$

Moreover these conditions hold at every compact optimizer when paired with an optimal flow in the full quantile program (the version using the minima, before relaxation to ordered cuts).

**Sufficiency.** Condition 2 extends each local inequality to $z$ outside its bin: there it reduces to equality of the masses or of the first moments. In the zero bin, $t_s=1$ dominates all the quantiles in $I_0$ and the masses match. Adding all the inequalities gives full coverage at least $rB_n(z)$ for every $z$. Thus $\mathrm{val}(k,n)\ge r$. Dividing this coverage bound by $z$ and letting $z$ decrease to zero shows that every visited live cutoff is positive: the positive-cutoff mass must already be at least $rn$, the full live mass. At each layer $q=\Pr(Y>a)$ arising from an interval of positive reward heights, the zero bin and all positive bins give equality: each contributes either the common mass times $q$ or the common first moment. Integration therefore gives selected body reward $rP_{n,k}(Y)$. This policy takes values above its Bellman threshold and rejects values below it; it may randomize at equality. Hence for the compact recurrence its expected body reward plus $c\sum_s x_s$ equals $D_{n,k}$. By condition 2, $\sum_s x_s=rn$. This yields $D_{n,k}=r(P_{n,k}(Y)+nc)$. Approximating the compact pair by ordinary laws gives the opposite bound.

**Necessity.** The [stationarity identities](README.md) give the visitation and selection masses in condition 2, and show that every visited live threshold is a body atom. For an optimal full flow the expected body reward plus $c\sum x_s$ attains the compact Bellman bound: its actual coverage dominates $rB_n$, the live-mass identity gives $\sum x_s=rn$, and $D_{n,k}=r(P_{n,k}(Y)+nc)$. Every visited decision must consequently be optimal at this threshold. At a positive atom this gives condition 1, and at zero only forced selections are live. In a positive bin $I_a$, subtract the contributions of the other bins from the full coverage guarantee. The other contributions cancel by condition 2; the zero bin contributes its common mass times $z$. The remaining inequality is condition 3.

For each positive bin, condition 3 says the weighted distribution of its policy cutoffs is less dispersed in convex order than the conditional beta variable, with equal means. If a positive threshold occurs in only one visited state, the cutoff has to be the conditional beta mean on its bin and the inequality follows immediately by Jensen. With repeated thresholds, the single mass and mean alone do not establish the within-bin inequality. This certificate concerns a single horizon; comparing these partitions at consecutive horizons remains open.
