# Which change of law produces the leading adjacent-horizon gain?

Fix $2\le k<n$, $N=n+1$ and $r=\operatorname{val}(k,n)$. Use mean-one normalization throughout. Write $H_*$ for the integrated upper quantile of the short optimizer, $c>0$ for its escaped mean and $M$ for its largest body atom. For a candidate $H$ put $S_t(H)=D_{t,k}(H)-rP_{t,k}(H)$ and $E=S_n(H)$. Write $\Delta=S_N(H_*)$. With $J(s)=\inf_H[(1-s)S_n(H)+s S_N(H)]$ over ordinary laws, the leading coefficient of the [mixed-horizon tangent gap](stability.md) is explicit:
$$
 \lim_{s\downarrow0}\frac{s\Delta-J(s)}{s^{1+1/k}}
 =\frac{k}{k+1}\,c\eta\left(\frac{\eta}{(k+1)r\binom n{k+1}}\right)^{1/k}.
$$
Here $\eta>0$ is the product of the short body's strict upper-tail probabilities at the longer all-accept-prefix thresholds with at least two slots left, as in the [highest-atom move](../atom-transfer/README.md). Thus moving probability from $M$ to $M+c$ achieves the entire leading improvement over the short optimizer when the longer horizon first receives weight. The formula still leaves the full-weight sign open.

## One finite program for the entire weight interval

For the longer rectangle use the [potential rows](README.md) with *mean* fixed at one. Set $V_{0,b}=0$, $V_{j,0}=j$, and allow the root to vary. Impose $h\ge0$, $d\ge0$, $h+d\ge1$ on each cell and $V_{j,b}\le N$; write $K_V$ for the minimum of all affine rows and the constant one. With $m=n-k$ and $U_t\sim\operatorname{Beta}(k,t-k)$ the same compact polytope gives
$$
 J(s)=\min_V\left[(1-s)V_{k,m}+sV_{k,m+1}
 -r\{(1-s)n\mathbb E K_V(U_n)+sN\mathbb E K_V(U_N)\}\right].
$$
For any feasible $V$ its envelope defines a mean-one compact law whose prophet rewards are the two indicated integrals, and whose online rewards are bounded above by the displayed coordinates. Conversely, the actual Bellman array of any mean-one law is feasible and its envelope majorizes the law's integrated quantile. Both comparisons preserve the required direction since the weights are nonnegative. Ordinary laws approximate the envelope law at both horizons simultaneously. This proves the formula; compactness, continuity and concavity of the integrals give attainment and a convex minimization at each fixed $s$. At $s=1$ the sign of this minimum is exactly the sign of $\operatorname{val}(k,N)-r$, because every prophet denominator lies in $[k,N]$. The local expansion below measures the behavior at the opposite endpoint.

## A scalar measure of the change above the last short threshold

For the trial law let $M_H=D_{n-k,1}(H)$, $h_H=G_H(M_H)$ and
$$
 u=G_H(M_H)-G_H(M_H+h_H)
   =\int_{M_H}^{M_H+h_H}\Pr(Y_H>x)\,dx .
$$
Use $Y_H$ for the body (the whole law for ordinary inputs). The short Bellman array of $H$ is within $O(\sqrt E)$ of the short optimizing array, and $M_H=M+O(\sqrt E)$, $h_H=c+O(\sqrt E)$. These are cell coordinates or differences thereof, after undoing the root normalization by the mean coordinate in the [quadratic growth bound](stability.md).

There is an exact short-slack bound before taking the near-optimal limit. Clip the body at $M_H$ and add the clipped mean to the escaped component. This preserves every call at a price at most $M_H$. The [threshold interlacing](../README.md#the-maximum-body-atom-identifies-the-horizon) places the largest reachable short decision threshold at the corner with one slot and no previous rejections, exactly $M_H$. Thus all short online values are preserved. Above $M_H$, each unit of height with survival $p$ originally contributed $B_{n,k}(p)$ to the prophet, and now contributes $np$ through the escaped mean. The clipped pair is approachable by ordinary laws, so its ratio is at least $r$. Therefore, with $L_n(p)=np-B_{n,k}(p)$,
$$
 E\ge r\int_{M_H}^\infty L_n(\Pr(Y_H>x))\,dx
 \ge r h_H L_n(u/h_H).
$$
The second inequality uses convexity of $L_n$ and Jensen on the indicated height interval (when $h_H>0$). As $E\to0$, $h_H\to c>0$ forces $u/h_H\to0$ since $L_n(p)>0$ for $p>0$. The leading term $L_n(p)\sim\binom n{k+1}p^{k+1}$ gives
$$
 E\ge(\beta+o(1))u^{k+1},\qquad \beta=r\binom n{k+1}c^{-k}.
$$

## Propagation to the longer root

The trial calls differ from the optimizer's calls by $O(\sqrt E)$ uniformly on $[0,M]$. In the [finite-knot call argument](stability.md), at a price in this range the old maximum can always be taken at a strictly positive knot or at one: the envelope starts with slope $M$ on a nonempty interval. No estimate at the zero endpoint is needed.

After the longer policy has rejected once its continuation is a short reachable state, with value error $O(\sqrt E)$. On the all-accept prefix let $z_j$ be the optimizing pair's long value minus the trial's long value when $j$ slots remain. At $j=1$ the trial value is $M_H+h_H+G_H(M_H+h_H)=M_H+2h_H-u$. At the optimum it is $M+2c$. Thus $z_1=u+O(\sqrt E)$.

For $j\ge2$ let $\theta_j=d_{n-k+j,j}(H_*)$ be the old threshold. It is strictly between zero and $M$. The new threshold is $\theta_j+z_{j-1}+O(\sqrt E)$, since the reject successor is a short reachable state. The [atom-transfer argument](../atom-transfer/README.md) gives a right neighborhood on which the old call is affine of slope $-\Pr(Y_*>\theta_j)$. Inductively $z_{j-1}$ is a nonnegative multiple of $u$ plus $O(\sqrt E)$ and tends to zero. Any displacement to the left of $\theta_j$ is therefore $O(\sqrt E)$, where the 1-Lipschitz call suffices. Using the trial-call estimate on $[0,M]$ now gives $z_j=\Pr(Y_*>\theta_j)z_{j-1}+O(\sqrt E)$. At the root this proves $z_k=\eta u+O(\sqrt E)$. The longer prophet differs by $O(\sqrt E)$ by the bounded beta density tilt. Consequently
$$
 \Delta-S_N(H)=\eta u+O(\sqrt E).
$$

These two scalar estimates also give the precise downward stability constant:
$$
 \limsup_{E\downarrow0}
 \frac{R_N(H_*)-R_N(H)}{E^{1/(k+1)}}
 =\frac{\eta}{P_{N,k}(H_*)}\,\beta^{-1/(k+1)} .
$$
Here the limit superior ranges over mean-one laws of positive short slack. Because $k>1$, $\sqrt E=o(E^{1/(k+1)})$. Equality is approached by the top-atom move with height $c$ and mass $e\downarrow0$: then $M_H=M$, $h_H=c$, $u=ce$, and $E=rcL_n(e)$ exactly. Ordinary rare-tail approximations to both horizons with errors $o(e^{k+1})$ preserve the conclusion.

## The mixed-horizon coefficient

For laws within $o(s^{1+1/k})$ of the mixed infimum, [stability](stability.md) gives $E=\Theta(s^{1+1/k})$. In particular $s\sqrt E=o(s^{1+1/k})$ since $k>1$. Their gain over the tangent is $s(\Delta-S_N(H))-(1-s)E$. Up to $o(s^{1+1/k})$ this is bounded above by the maximum over $u\ge0$ of $s\eta u-\beta u^{k+1}$, using $u=O(s^{1/k})$. The maximum occurs at $u_s=(s\eta/[(k+1)\beta])^{1/k}$. Conversely take the top-atom move with $e=u_s/c$ for sufficiently small $s$. It has $E\sim\beta u_s^{k+1}$ and the displayed long-slack estimate, so attains this upper bound to leading order. Its mixture score can be approached by ordinary laws at each $s$. Substitution gives the claimed limit.

## Shape of an asymptotically optimal change

For any laws within $o(s^{1+1/k})$ of the mixed infimum, $u/u_s\to1$ and $E/(\beta u_s^{k+1})\to1$. Indeed the ratios $u/u_s$ are bounded and the polynomial $s\eta u-\beta u^{k+1}$, after scaling by its maximum, is a fixed function of $u/u_s$ with its unique maximum at one. The achieved leading gain forces this maximum in the limit. The gain identity then gives the assertion for $E$. Writing $A$ for the displayed leading coefficient and $\alpha=1+1/k$, this gives $E\sim (A/k)s^\alpha$ and $\Delta-S_N(H)\sim\alpha A s^{1/k}$. Both one-sided derivatives of $J$ also equal $\Delta-\alpha A s^{1/k}+o(s^{1/k})$: bound the derivatives of the convex tangent gap by its left and right secants between $s$ and $(1\pm d)s$, use the coefficient limit at fixed $0<d<1$, then let $d\downarrow0$.

On the interval $I_H=[M_H,M_H+h_H]$ let $z=u/h_H$. The trial survival is nearly constant there in the precise sense
$$
 \frac1{h_H}\int_{I_H}\left|\frac{\Pr(Y_H>x)}{z}-1\right|^{k+1}dx\longrightarrow0.
$$
Indeed $rh_H L_n(z)\sim E$, so the clipping and Jensen inequalities leave only $o(E)$ for the Jensen gap on $I_H$, for excess prophet above this band, and for the clipped pair's short slack. To turn the Jensen gap into the stated norm, note that
$$
 L_n''(v)=n(n-1)\binom{n-2}{k-1}v^{k-1}(1-v)^{n-k-1}.
$$
For $0<z\le1/4$ and $w\in[0,1]$, Taylor's integral remainder yields $L_n(w)-L_n(z)-L_n'(z)(w-z)\ge C_{k,n}|w-z|^{k+1}$ with $C_{k,n}>0$. For $w>z$ integrate between one quarter and halfway from $z$ to $w$, where $v\ge(w-z)/4$, $1-v\ge3/8$ and $w-v\ge(w-z)/2$. For $w<z$ use $[(w+z)/2,z]$ where $v\ge(z-w)/2$, $1-v\ge3/4$ and $v-w\ge(z-w)/2$. The equal case is immediate. The linear Taylor term integrates to zero since $z$ is the average survival on $I_H$. Dividing the remaining $o(E)$ by $h_H z^{k+1}$ proves the claim.

For $k=2,n=3$, the longer root threshold lies in the top positive-height interval of the short optimizer, so $\eta=q$ in the [two-slot formula](../atom-transfer/fixed-calls.md). The square of the leading coefficient is $4c^2q^3/(27r)$. The [exact numerical replay](leading-check.py) encloses the coefficient strictly between $0.04336909$ and $0.04336910$.

Two independent Codex reviews checked the clipping inequality and the propagation through the longer Bellman states. A reviewer also checked the coefficient and the tail-profile estimate. [Lean 4](stability-lean/README.md) verifies the reduced scalar maximum and uniqueness of its maximizer. The reduction to that scalar problem remains a written proof.
