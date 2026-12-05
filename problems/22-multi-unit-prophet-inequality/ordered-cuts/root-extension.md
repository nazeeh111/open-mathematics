# Splitting a calibrated dual at its last step

One possible horizon induction keeps a short calibrated adversary after a rejection at the new terminal vertex and supplies a second calibrated adversary after a selection. This operation is feasible, but retaining a near-optimal short adversary fails even at the first nontrivial one-choice step. More precisely, **every calibrated three-draw dual with ratio at most the two-draw value has a rejection branch whose two-draw ratio exceeds that value by more than $10^{-4}$.** This concerns the conditional dual witness. The one-choice horizon inequality itself holds.

## Exact cost of joining two branches

Use finite measures in the [calibrated dual](calibrated-dual.md), whose constraints and objective ratio are homogeneous. Write $B_{t,j}(q)=\mathbb E\min(j,\operatorname{Bin}(t,q))$ and $C_j(\mu)=j\int q\,d\mu+\int q\sum Z_{a,b}\,d\mu$ for its numerator. For capacity zero set $C_0=0$. Let $n>k\ge1$. Take an $n$-draw calibrated rejection branch $\mu$ of capacity $k$ and a calibrated probability measure $H$ of capacity $k-1$ for $n$ draws. Scale $\mu$ so $\int q\,d\mu=1$. Append a rejection to its words, and a selection to those of $H$. Give the latter measure weight $l=(1-\int q\,dH)^{-1}$, assuming the denominator is positive.

At the new endpoint the selected mass $l$ equals the integral of $q$ over both branches. Every earlier calibration equation is a sum of the equations in its contributing branches. The long numerator is $C_k(\mu)+l(1+C_{k-1}(H))$. Indeed, the new rejection contributes 1, and the change of the baseline capacity on the selection branch contributes $l\int q\,dH=l-1$. Against a target ratio $u$, the exact long numerator minus $u$ times its benchmark is therefore
$$
 C_k(\mu)-u\int B_{n,k}\,d\mu
 -u\int q\Pr(\operatorname{Bin}(n,q)<k)\,d\mu
 +\frac{1+C_{k-1}(H)-u\int B_{n+1,k}\,dH}{1-\int q\,dH}.
$$
The middle term uses a single independent Bernoulli trial to extend the benchmark.

## The one-choice obstruction

Take $k=1,n=2$, $p=2-\sqrt2$, $r=(2+\sqrt2)/4$, $x=2(1-r)$. In the one-cell short rectangle let $S,R$ be the measures arriving via selection and rejection. Calibration gives $S([0,1])=1$. Against the matrix entry $x$, the two cut payoffs minus $r B_{2,1}(q)$ are exactly $r(q-p)^2$ on $S$ and $rq^2$ on $R$. This follows by expanding $B_{2,1}=2q-q^2$. Thus $r$ is a lower bound. It is sharp: use $S$ of mass one at $p$ and $R$ of mass $(1-p)/h$ at $h>0$ and let $h$ decrease to zero. The slack goes to zero and the denominator is at least $\int q=1$.

Write $D=C_1(\mu)-r\int B_{2,1}\,d\mu$. If the short ratio is at most $r+10^{-4}$ then $0\le D\le 2\cdot10^{-4}$, since $B_{2,1}\le2q$. For $A=\int q(1-q)^2\,d\mu$, the limiting target is $A_0=1-p+p(1-p)^2$. The function $f(q)=q(1-q)^2-q$ satisfies $|f'|\le4/3$ and $|f(q)|\le2q^2$. Since $A=1+\int f\,d(S+R)$, Cauchy–Schwarz on the probability $S$ and the exact slack identity give
$$
 |A-A_0|\le (4/3)\sqrt{D/r}+2D/r.
$$

On the added selection branch put $z=\int(1-q)\,dH$. For $z>0$, Jensen's inequality for the cube gives
$$
 \frac{1-r\int B_{3,1}\,dH}{z}
 \ge \frac{1-r}{z}+rz^2\ge 3\left(\frac{r(1-r)^2}{4}\right)^{1/3}.
$$
The last inequality is AM–GM. The bound is greater than $0.49$ using $0.85<r<0.854$. On the other hand $0.58<p<0.59$ gives $A_0<0.525$ and hence $rA<0.47$ under the assumed short ratio. The exact long slack at target $r$ is $D-rA$ plus the selection-branch term and is strictly positive.

Conversely every calibrated three-draw one-choice dual of ratio at most $r$ admits this split. Only paths ending with rejection visit the earlier interior cell, so conditioning on that branch preserves its calibration. If its layer integral vanishes, endpoint calibration forces every selected-branch layer to equal one and every rejection-branch layer to equal zero almost everywhere. Such a witness of positive benchmark has ratio one. Otherwise normalize its layer integral to one; endpoint calibration forces the selection branch to have positive finite mass $l$ and $z=1/l$. The preceding argument proves the asserted quantitative gap. For larger capacities the two branches share earlier interior vertices, where their calibration errors may cancel. A successful induction may need to change the short witness or exploit that cancellation.

At two selections, even freely chosen separately calibrated branches [fail from eight to nine draws](root-split-obstruction/README.md). Every successful nine-draw witness must have opposite calibration errors in the two branches at a shared cell.
