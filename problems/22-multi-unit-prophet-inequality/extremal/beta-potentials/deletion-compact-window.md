# Uniform rejection deletion covers the large scaled layers

Fix a capacity $k\ge2$. For all sufficiently large $N$, uniform rejection deletion transfers any optimal full quantile flow at $N$ to a short flow whose layer guarantee is at least $\operatorname{val}(k,N)$ throughout $Nq\ge Z_k$, for a constant $Z_k$ depending only on $k$. Together with the [small-layer estimate](deletion-low-layer.md), this leaves the compact range $c_k\le Nq\le Z_k$ for the same projected flow.

## A contracted-coverage inequality

Put $n=N-1$, $R=N-k$, $r=\operatorname{val}(k,N)$ and $a=R/(R+1)$. Write $x_{j,b},y_{j,b}$ for long visit and selection masses at a state with $j$ slots and $b$ rejections remaining. Let $F$ be the total forced selection mass, and write
$$
X=\sum_j x_{j,1},\qquad g=\sum_j y_{j,1},\qquad
h=\sum_j(x_{j,1}-y_{j,1}).
$$
Thus $h=X-g$ is the probability of reaching a forced state with positive remaining capacity. In the longer flow the identity
$$
F=\sum_j j(x_{j,1}-y_{j,1})
$$
counts the number of forced selections after the last rejection. Delete a uniformly sampled rejection rank, as in the [decision-flow projection](../../ordered-cuts/deletion-coupling/README.md). The shorter forced selection mass is $F'=F+g/R$. Every long forced selection stays forced. A long selection that was not forced becomes forced exactly when it had one remaining rejection and that rejection is deleted.

For a short nonforced state $(j,b)$ with $1\le b<R$, suppress the slot index and use subscripts $b$ and $+$ for the long states with $b$ and $b+1$ rejections remaining. The projected selection and visit masses are
$$
y'=\frac{(R-b)y_b+(b+1)y_+}{R},\qquad
x'=Z-\frac{x_+-y_+}{R},\qquad
Z=\frac{(R-b)x_b+(b+1)x_+}{R}.
$$
Indeed, a long $b$ state contributes when deletion occurred in its past, a possibility with weight $(R-b)/R$. A long $b+1$ state contributes when deletion is still pending, with weight $(b+1)/R$, with the mass of the deleted current rejection then removed. The long rejection edge into state $(j,b)$ gives $x_b\ge x_+-y_+$. Hence
$$
RZ\ge(R+1)(x_+-y_+), \qquad x'\ge a Z.
$$

Let $A_N(q)$ and $A'(q)$ be the full long and projected short coverage, respectively. A flow's coverage is $k$ minus the sum of statewise excesses $(y-qx)_+$. A forced state contributes excess $(1-q)y$. Using convexity of the positive part and the preceding contraction, the short nonforced excess is at most
$$
\sum_{\mathrm{long\ interior}}(y-aqx)_+
-\frac1R\sum_j(y_{j,1}-aqx_{j,1})_+.
$$
Each long interior column other than $b=1$ appears with total coefficient one in this bound. Column $b=1$ has coefficient $(R-1)/R$. Substituting the forced excesses and using $A_N(aq)\ge rB_{N,k}(aq)$ gives
$$
\begin{aligned}
A'(q)
&\ge rB_{N,k}(aq)+Fq(1-a)-\frac{g}{R}(1-q)
    +\frac1R\sum_j(y_{j,1}-aqx_{j,1})_+\\
&=rB_{N,k}(aq)+Fq(1-a)+\frac{gq}{R}
    -\frac1R\sum_j\min(y_{j,1},aqx_{j,1})\\
&\ge rB_{N,k}(aq)+\frac{q}{R+1}\bigl[F-h+g/R\bigr].
\end{aligned}
$$
This inequality holds on the entire unit interval.

## A uniform survival bound

The long optimal flow admits the [beta allocation](occupancy.md) of $rN$ units of $\nu=\operatorname{Beta}(k,N-k)$ across its live states. For an interior state write $\alpha_s=y_s/x_s$ when $x_s>0$. Its assigned beta mean is $\alpha_s$. For any fixed $0<\theta<1$, Jensen's inequality in each assigned bin and the beta moment formula give
$$
\sum_{\mathrm{interior}\ s}x_s e^{\theta N\alpha_s}
\le rN\,\mathbb E_\nu e^{\theta N U}
\le N(1-\theta)^{-k},
$$
since $\mathbb E(NU)^j=N^j(k)_j/(N)_j\le(k)_j$.

Follow only the row with all $k$ slots still available. After $i$ rejections let $v_i$ be the probability no selection has been made and $L_i=-\log v_i$. Then $v_0=1$ and $v_{i+1}=v_i(1-\alpha_i)$. Because every interior threshold is a positive body atom, $\alpha_i\le p_+=\Pr(Y>0)$. The [positive-frequency bound](../positive-frequency.md) gives $p_+\to0$ for fixed $k$, uniformly over the optimizers. For large $N$ this gives $L_{i+1}-L_i\le2\alpha_i$.

Partition the row into consecutive blocks of length at most $\lfloor\theta N/4\rfloor$, using full blocks except possibly the last. On a block with $\ell$ states, let $L_{\rm end}$ denote the value just after the block. Jensen's inequality on that block and the global exponential bound, with $C=(1-\theta)^{-k}$, give
$$
\sum_{\rm block}\alpha_i
\le \frac{\ell}{\theta N}
\left[L_{\rm end}+\log(CN/\ell)\right].
$$
Indeed $e^{-L_i}\ge e^{-L_{\rm end}}$ on the block. Summing the increments and moving the term at most $L_{\rm end}/2$ to the left gives
$$
L_{\rm end}\le 2L_{\rm start}
   +\frac{4\ell}{\theta N}\log(CN/\ell).
$$
For fixed $\theta$, the number of blocks is bounded independently of $N$, and $u\log(C/u)$ is bounded on $0<u\le1$. Starting at $L_0=0$ proves $v_R\ge\eta_k>0$ uniformly for large enough $N$. The event counted by $v_R$ reaches the forced boundary with all $k$ slots. Hence $F-h\ge(k-1)\eta_k>0$. See also the [terminal survival proof](../terminal-survival.md) for a route using threshold bounds.

## The large-layer comparison

Write $T_s(p)=\Pr(\operatorname{Bin}(s,p)<k)$ and $M_s(p)=\Pr(\operatorname{Bin}(s,p)=k-1)$. The capped count derivative is $B'_{n,k}(p)=nT_{n-1}(p)$, and adding a draw gives $B_{N,k}(p)-B_{n,k}(p)=pT_n(p)$. Since $T_{n-1}$ is nonincreasing,
$$
\begin{aligned}
B_{n,k}(q)-B_{N,k}(aq)
&\le n(1-a)qT_{n-1}(aq)-aqT_n(aq)\\
&=\frac{(k-1)q}{R+1} T_{n-1}(aq)+a^2q^2 M_{n-1}(aq).
\end{aligned}
$$
The last step uses $T_{n-1}(p)-T_n(p)=pM_{n-1}(p)$.

Let $z=Nq$. For fixed $k$ and sufficiently large $N$, both tails on the right are at most
$$
e^{-z/4}\sum_{j=0}^{k-1}\frac{z^j}{j!}.
$$
This follows by bounding each binomial term with $a\ge1/2$ and $n-k\ge N/2$. Thus, uniformly over $0<q\le1$,
$$
\frac{B_{n,k}(q)-B_{N,k}(aq)}{q/N}
\le [2(k-1)+z]e^{-z/4}\sum_{j=0}^{k-1}\frac{z^j}{j!}.
$$
The right side tends to zero as $z$ increases. The positive term in the contracted-coverage bound is at least $(q/N)(k-1)\eta_k$, since $R+1\le N$. Choose $Z_k$ so the displayed tail bound is below $(k-1)\eta_k$ whenever $z\ge Z_k$. Using $r\le1$ then gives $A'(q)\ge rB_{n,k}(q)$ on that range.

The estimate controls the large scaled layers independently of the association between labels and states inside the compact window.

## The transition in the contracted benchmark

For fixed $k\ge2$ put $T(z)=\Pr(\operatorname{Pois}(z)<k)$ and $M(z)=\Pr(\operatorname{Pois}(z)=k-1)$. The exact limiting cost of using the contraction $a$ at scaled layer $z$ is
$$
 \frac{N}{q}\{B_{n,k}(q)-B_{N,k}(aq)\}
 \longrightarrow H_k(z)=(k-1)T(z)+\tfrac12 zM(z),\qquad q=z/N.
$$
Convergence is uniform on every bounded interval of $z\ge0$, interpreting the left side by continuity at zero.

Indeed let $u=aq$, $d=q-u$. Taylor expansion at $u$ and the one-trial increment give the difference as
$$
 \frac{(k-1)q}{R+1}T_{n-1}(u)
 +a^2q^2 M_{n-1}(u)
 -\tfrac12 n(n-1)d^2 M_{n-2}(u)+O(n^3d^3).
$$
The remainder bound is uniform because the third derivative of the capped binomial mean is a third forward difference of the capped count averaged under a binomial law, multiplied by $n(n-1)(n-2)$; the forward difference is bounded by two. Since $d=q/(R+1)$, the scaled remainder is $O_k(Nq^2)$ on bounded scaled intervals. The finitely many binomial probabilities converge uniformly there by their explicit formulas. The two point-mass terms after scaling have respective limits $zM(z)$ and $-zM(z)/2$.

In particular $H_k(0)=k-1$, $H_k(\infty)=0$, and
$$
 H'_k(z)=\tfrac12(2-k-z)M(z)<0\quad(z>0).
$$
Along any subsequence on which $F-h\to s$, the scalar sufficient condition from the contracted-coverage inequality has just one limiting transition, at $z_s$ solving $r_*H_k(z_s)=s$, where $r_*=\lim_N\operatorname{val}(k,N)$. Indeed $s\ge(k-1)\eta_k>0$ and $F-h\le(1-1/k)F\to(k-1)(1-r_*)$. The latter inequality follows from $F\le kh$; the arrow here denotes the limit of the upper bound. The [finite deficit bound](../../near-capacity/growing-rejections.md) gives $r_*\ge1-1/(2\sqrt{k})>1/2$, so $s<r_*(k-1)$ and the root is positive and unique. For each compact scaled interval strictly above that root, the scalar test proves transfer eventually along the subsequence. Strictly below it the scalar test is insufficient, even though another estimate can still prove transfer there. This characterization does not assume convergence of the individual optimal terminal probabilities $h$.

## Exact finite shape of the scalar test

Suppose $R=N-k\ge2$ and $k\ge2$. Write $D(q)=[B_{n,k}(q)-B_{N,k}(aq)]/q$ and extend it continuously at zero. **For every $k\ge3$, $D$ is strictly decreasing. For $k=2$, it has exactly one interior maximum**, increasing before the maximum and decreasing afterwards. Thus the limiting monotonic shape has a finite two-slot exception near zero.

To prove this, set $U_t(q)=\Pr(\operatorname{Bin}(t,q)>k)$. The binomial sum gives $B_{t,k}(q)-q B'_{t,k}(q)=kU_t(q)$: the terms with at most $k$ hits in the capped sum contribute exactly $tq\Pr(\operatorname{Bin}(t-1,q)<k)$. Therefore $q^2D'(q)=k[U_N(aq)-U_n(q)]$. The ratio of the derivatives of the two tails on the open interval is
$$
 L(q)=C\frac{(1-aq)^{R-1}}{(1-q)^{R-2}},\qquad
 C=\frac{N}{R-1}a^{k+1}.
$$
Indeed $U'_t(q)=t\binom{t-1}{k}q^k(1-q)^{t-k-1}$. The logarithmic derivative of $L$ has the sign of $aq-2/(R+1)$. Hence $L$ first falls and can only rise thereafter. The tail difference starts at zero and ends strictly negative since $n>k$ and $a<1$. Its derivative has the sign of $L-1$. If $C\le1$, it follows that the difference is strictly negative throughout the open interval. If $C>1$, the difference starts positive and crosses zero exactly once, from positive to negative; any final increasing segment stays negative by its endpoint value. This reasoning also covers $R=2$, when $L$ decreases throughout.

At fixed $R$, $C$ decreases strictly with $k$ because its successive ratio is $a(N+1)/N<1$. At $k=2$, the numerator of $C-1$ over denominator $(R-1)(R+1)^3$ is $2R+1>0$. At $k=3$, the numerator of $1-C$ over denominator $(R-1)(R+1)^4$ is $2R^3-2R^2-3R-1>0$ for $R\ge2$. This proves the classification.

At two slots the maximum occurs at $q\sim 4/(3R^2)$. Indeed for bounded $w\ge0$, the formula for $C$ and integration of the logarithmic derivative give $L(w/R^2)=1+(2-2w)/R^3+O(R^{-4})$ uniformly. At $q=w/R^2$ the tail difference equals the integral of $(L-1)U'_n$ from zero to $q$. Substituting $s=x/R^2$ and dividing by the positive factor $n\binom{n-1}{2}/R^9$ gives a uniform limit $\int_0^w(2-2x)x^2\,dx$, since $(1-x/R^2)^{R-2}\to1$. Its sign changes at $4/3$; uniqueness of the finite crossing gives the equivalent.

In particular, for every fixed $k\ge2$ and sufficiently large $N$ the scalar sufficient condition has exactly one finite transition on $(0,1)$. At zero $r(R+1)D(0)=r(k-1)$ exceeds $F-h+g/R$ eventually by the strict limiting upper bound above. At one the exponential tail bound gives $r(R+1)D(1)\to0$, whereas $F-h$ stays positive. The transition is the unique root of $r(R+1)D(q)=F-h+g/R$, on the decreasing branch even for two slots. The actual projected coverage may succeed below this root.
