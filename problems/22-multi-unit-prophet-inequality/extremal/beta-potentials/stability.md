# Sharp one-sided stability of the adjacent-horizon test

Fix $1\le k<n$, $N=n+1$, and normalize each law to have short online reward $D_{n,k}=1$. Write $H$ for its integrated upper quantile (possibly with escaped mean), $H_*$ for the [unique normalized compact optimizer](../uniqueness.md), and $R_t(H)=D_{t,k}(H)/P_{t,k}(H)$. Define
$$
 \varepsilon=1/\operatorname{val}(k,n)-P_{n,k}(H)
 =1/\operatorname{val}(k,n)-1/R_n(H).
$$
For constants depending only on the fixed pair $(k,n)$ and sufficiently small $\varepsilon$,
$$
 -C\varepsilon^{1/(k+1)}\le R_N(H)-R_N(H_*)\le C\sqrt\varepsilon .
$$
The exponent on the left is sharp, even when the inputs $H$ are restricted to ordinary laws. The comparison concerns the longer ratio of short nearly worst-case laws. It leaves the sign of $R_N(H_*)-\operatorname{val}(k,n)$ open.

## Quadratic growth at the maximizing potential

Let $F$ be the [finite beta objective](README.md), $V_*$ its unique maximizing array at root one, and $V$ any feasible array. In Euclidean norm on the free coordinates there is $c_0>0$ depending on $(k,n)$ such that
$$
 F(V_*)-F(V)\ge c_0\|V-V_*\|^2 .
$$
At $V_*$, every affine row attains the envelope on a positive-length interval. One way to see this is the tight [beta allocation](occupancy.md). Its cells form an optimal full flow: the assigned masses and moments, including the forced virtual mean, give the full coverage inequalities by Jensen. Every interior cell of such a flow has positive visitation by [stationarity](../README.md#zero-mass-is-determined-by-the-value). The forced row has positive mass as well. The allocating measures are dominated by the beta probability and supported on active rows. This proves the assertion, including for coincident rows.

Group identical lines. The distinct active lines have consecutive nondegenerate intervals $I_g$ of minimality, in decreasing slope order. At each internal junction exactly two groups meet: a third different line through the junction could not also be minimal on a positive-length interval. The beta density is positive there. For a unit direction $d$ in potential space let $h_g(p;d)$ be the minimum of the directional line variations in group $g$. These are uniformly bounded and uniformly Lipschitz in $p$ for unit $d$, and depend continuously on $d$ in the supremum norm. The right directional derivative is
$$
 L(d)=n\sum_g\int_{I_g}h_g(p;d)\,d\nu(p)\le0,
$$
where $\nu=\operatorname{Beta}(k,n-k)$. This follows by bounded convergence and the unrestricted maximum. The integral of the original groupwise choices is exactly $F(V_*)+tL(d)$ at displacement $td$, and it upper-bounds the true minimum integral.

If $L(d)=0$, there must be a junction $p_0$ at which the two functions $h_g(p_0;d)$ differ. Otherwise, on a neighborhood of each junction the old line separation equals its positive slope difference times $|p-p_0|$, while the perturbation of their difference is at most $t$ times a Lipschitz constant times $|p-p_0|$. For small $t$ the old group therefore remains minimal on each side. Nonadjacent groups are separated there and all nonminimal groups are separated away from the junction neighborhoods. This would make the actual objective equal to $F(V_*)+tL(d)=F(V_*)$ along a nontrivial segment, contradicting uniqueness. This argument also rules out zero-derivative directions if there are no junctions.

For directions $d'$ sufficiently close to this $d$, the difference at $p_0$ keeps its sign and magnitude at least some $a>0$. On the side where the old minimal group has the larger perturbation, compare it to the competing adjacent group over a strip of length $bt$ next to $p_0$. Choose $b>0$ so the old line separation there is at most $at/4$. The Lipschitz bounds then give, for $t$ sufficiently small, a decrease of at least $at/2$ from the groupwise upper envelope on that strip. Its beta mass is bounded below by a positive constant times $bt$. Hence $F(V_*+td')\le F(V_*)+tL(d')-c_dt^2$ uniformly in those directions. Directions with $L(d)<0$ instead have a uniform linear loss in a neighborhood by continuity. A finite cover of the unit sphere gives the local quadratic bound. On the rest of the compact feasible polytope the bound follows from continuity and uniqueness.

More explicitly, let $q$ run over internal junctions, let $\sigma_q>0$ be the absolute difference of the two adjacent envelope slopes there, and let $b_q(d)=h_{\rm left}(q;d)-h_{\rm right}(q;d)$. If $f_\nu$ denotes the beta density, then uniformly for unit directions
$$
 F(V_*+td)=F(V_*)+tL(d)
 -\frac{nt^2}{2}\sum_q f_\nu(q)\frac{b_q(d)^2}{\sigma_q}+O(t^3).
$$
Indeed switching can occur only within strips $|p-q|\le Bt$ for some uniform $B$, by the positive slope separations, bounded perturbations and strict separation of nonneighboring groups. On writing $p=q+ty$, the switch loss divided by $t$ differs by $O(t)$ from the triangle $(|b_q(d)|-\sigma_q|y|)^+$ on the side selected by the sign of $b_q(d)$, and from zero on the opposite side. This follows from uniform Lipschitz continuity of the directional lines and of the positive-part function, including when $b_q(d)=0$. The density differs from $f_\nu(q)$ by $O(t)$ within the strip. Integration gives the formula. If all rows are distinct at the optimum, $L$ is linear and vanishes by optimality, and the displayed quadratic form for the loss is positive definite. Ties require the groupwise directional minima in both terms.

## Evaluating another horizon

Take $V$ to be the true short Bellman array of $H$. Then $H\le K_V$ and $P_{n,k}(H)\le F(V)\le F(V_*)$. The optimal envelope is exactly $H_*$: it dominates $H_*$ and has the same beta integral, and both are continuous. The growth bound and the fixed affine formulas for the rows now give
$$
 \|K_V-H_*\|_\infty=O(\sqrt\varepsilon),
 \qquad \int(K_V-H)\,d\nu\le\varepsilon/n .
$$
In particular the upper bound $H\le H_*+O(\sqrt\varepsilon)$ holds even for ordinary laws whose value at $p=0$ is zero.

For a fixed price bound $D$, the compact call is $G_H(d)=\max_{0\le p\le1}(H(p)-pd)$. At every $0\le d\le D$ there is a maximizing $p$ for $H_*$ among its finitely many knots and the endpoints. At an interior knot $p$, take an interval $[p-\delta,p]$ with $\delta=\sqrt\varepsilon$. Its beta mass is bounded below by a positive constant times $\delta$. Somewhere in this interval $K_V-H=O(\varepsilon/\delta)$. Monotonicity of $H$ and the bounded slope of $H_*$ imply $H(p)\ge H_*(p)-O(\sqrt\varepsilon)$. At one use $H(1)=\mu$, a coordinate of the true potential. At zero take $\delta=\varepsilon^{1/(k+1)}$ and use the interval $[0,\delta]$, whose beta mass is at least a constant times $\delta^k$. At some point $u$ there,
$$
 H(u)-ud\ge H_*(0)-O(\sqrt\varepsilon+\varepsilon/\delta^k+D\delta).
$$
The finite knot set makes all bounds uniform over the indicated prices. Thus $G_H-G_{H_*}$ is bounded above by $O(\sqrt\varepsilon)$ and below by $-O(\varepsilon^{1/(k+1)})$. The result at $\varepsilon=0$ follows from uniqueness.

Bellman updates are monotone in both continuation values and add a common translation to the output when both inputs are translated. Their difference at the same ordered successor values is precisely the call difference at the successor margin. At the fixed longer horizon all relevant margins are bounded by a constant depending on $N$ (the mean is at most $1/k$). Induction therefore carries the two one-sided bounds to the longer online value, with a factor at most $N$. For the prophet, the longer beta measure has density ratio $n(1-p)/(n-k)$ to $\nu$, so both sides of its error are $O(\sqrt\varepsilon)$. The optimal longer denominator is positive, hence so are the nearby denominators uniformly. Division proves the stated result.

## Sharpness

Use the [highest-atom perturbation](../atom-transfer/README.md) of $H_*$. Its height $h>0$ can be fixed while its moved probability $e$ tends to zero. The short online reward remains one, and its prophet decreases by $h\mathbb E(\operatorname{Bin}(n,e)-k)^+$, asymptotic to $h\binom n{k+1}e^{k+1}$. At $N$ its online reward decreases by $h\eta e$ for a fixed $\eta>0$, while its prophet decreases by $O(e^{k+1})$. The longer ratio therefore decreases from $R_N(H_*)$ by an amount asymptotic to a strictly positive constant times $e$. The [ordinary rare-tail approximation](../../compact.md) can make both ratio errors $o(e^{k+1})$ for each member of this family; rescaling to short online reward one preserves the ratios. No exponent larger than $1/(k+1)$ can bound the negative deviation uniformly near the short optimum.

The square-root upper exponent is sharp already at $k=2,n=3$. Use the mean-one [one-rejection family](../../one-rejection/README.md) with survival $p,q$ on $(0,a),(a,1)$, $a=q/(1-p+q)$, $c=1-a$. Fix $q$ at its exact optimizing value and vary $p$ near the true optimizer $p_*$. The short ratio is the smooth rational function in the one-rejection formula. Its derivative in $p$ vanishes at the interior minimum. Consequently $\varepsilon=O((p-p_*)^2)$ even after normalizing the online reward, since ratios are scale invariant.

In this neighborhood the [four-draw formulas](../atom-transfer/fixed-calls.md) give $a<\theta=(2-p)a<1$, $D=3-pa+c+q(1-\theta)$ and $P=4c+aB(p)+cB(q)$, with $B(x)=4x-4x^3+2x^4$. At fixed $q$, $a'=a^2/q$,
$$
 -D'=a(1-q)+a'\{p+1+q(2-p)\},\qquad P'=a B'(p)-a'\{4-B(p)+B(q)\}.
$$
The [exact derivative check](stability-check.py) uses rational enclosures of the optimizing $p,q$ and verifies $(D'P-DP')/P^2>0.06$. A positive displacement of $p$ therefore raises the longer ratio by an amount of first order in that displacement. This rules out any upper exponent greater than $1/2$ for this pair. Ordinary approximations with ratio errors $o((p-p_*)^2)$ give the same obstruction.

## Exact departure from the short optimum for a mixed horizon

Return to mean-one normalization. Put $r=\operatorname{val}(k,n)$, $S_t(H)=D_{t,k}(H)-rP_{t,k}(H)$, and $\Delta=S_N(H_*)$ with the optimizing pair also scaled to mean one. Consider the [mixed-horizon trial slack](../atom-transfer/README.md)
$$
 J(s)=\inf_H\{(1-s)S_n(H)+sS_N(H)\},\qquad 0\le s\le1 ,
$$
over ordinary mean-one laws. The deviation from its tangent has **exact order**
$$
 s\Delta-J(s)=\Theta_{k,n}(s^{1+1/k})\qquad(s\downarrow0).
$$
Both one-sided derivatives of $J$ at positive $s$ approach $\Delta$ from below at order $s^{1/k}$.

Indeed, set $E=S_n(H)\ge0$, $a=1/(k+1)$. On dividing the law by its short online reward, the root-normalized error is $E/(rD_{n,k}(H))$, comparable to $E$ since $k\le D_{n,k}(H)\le n$. The reciprocal $1/D_{n,k}(H)$ is a potential coordinate and differs from its optimizer counterpart by $O(\sqrt E)$. Returning to mean one in the online lower and prophet upper estimates therefore yields $S_N(H)\ge\Delta-C E^a$. Away from $E=0$ the same inequality holds after enlarging $C$, by boundedness of the mean-one rewards. It follows that
$$
 s\Delta-J(s)\le \sup_{E\ge0}\{Cs E^a-(1-s)E\}=O(s^{1/(1-a)}).
$$
The highest-atom move gives the matching lower bound in the cited mixed-horizon proof. For the derivative statement use convexity of $G(s)=s\Delta-J(s)$: both one-sided derivatives lie between $G(s)/s$ and $(G(2s)-G(s))/s$ when $0<s<1/2$.

More precisely, for any laws within $o(s^{1+1/k})$ of the mixed infimum, write $E_s$ for their short slack and $S_{N,s}$ for their long slack. Then
$$
 E_s=\Theta(s^{1+1/k}),\qquad \Delta-S_{N,s}=\Theta(s^{1/k}).
$$
For small $s$, the gain $s(\Delta-S_{N,s})-(1-s)E_s$ is bounded below by a positive multiple of $s^{1+1/k}$ and above by $CsE_s^a-(1-s)E_s$. Its positivity gives $E_s=O(s^{1+1/k})$, while $CsE_s^a$ alone must cover that lower bound, giving the reverse inequality. Dividing the gain by $s$ and using $\Delta-S_{N,s}\le CE_s^a$ proves the remaining claim. These local estimates still allow either sign for $J(1)$.

The [Lean 4 replay](stability-lean/README.md) checks the upper and lower scalar tradeoff bounds after substituting $s=u^k$. The envelope growth, probability estimates and their application to the IID problem are in the written argument.
