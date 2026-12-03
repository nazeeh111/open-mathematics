# Uniform rejection deletion at the rarest layers

Fix $k\ge1$, write $N=n+1$, $R=N-k$, and let $r=\mathrm{val}(k,N)$. Take any optimal full-coverage long flow forced to fill the remaining slots on the boundary. Delete a uniformly chosen rejection in its sampled word and let $A'(q)$ be the shorter quantile policy's coverage. There are constants $z_k>0$ and $n_k$ such that
$$
 A'(q)\ge r B_{n,k}(q) \qquad (n\ge n_k,\ 0\le q\le z_k/N).
$$
Here $B_{n,k}(q)=\mathbb E\min(k,\operatorname{Bin}(n,q))$. The [earlier finite estimate](deletion-window.md) covers up to order $N^{-1-1/k}$ at fixed $k$.

## Which states can receive a very small label?

Use the mean-one compact optimum $(Y,c)$, with $Y\le N$. Its escaped mean $c$ is [bounded below](../finite-limit-error.md) at fixed $k$ for all sufficiently large $N$, and $r$ stays bounded away from one. Waiting until the last draw earns at least $Nc$. Since the compact prophet equals $Nc+P_{N,k}(Y)$ and its ratio is $r$, there is $h_k>0$ with $P_{N,k}(Y)\ge h_kN$. For $\delta=h_k/(2k)$, reduce $h_k$ if necessary so $0<\delta<1$. The top-$k$ sum is at most $k\delta N$ plus $N$ times the number of observations exceeding $\delta N$. Hence $\Pr(Y>\delta N)\ge h_k/(2N)$.

Allocate the measure $rN\nu$, $\nu=\operatorname{Beta}(k,R)$, among the live long cells. Each interior cell with visit mass $x$ and acceptance probability $t$ receives mass $x$ with label mean $t$. These labels lie in the quantile bin of its Bellman threshold. The [binwise convex-order condition](../beta-certificate.md) proves such allocations exist for any optimal full flow, using the [finite subset allocation criterion](occupancy.md) within each bin. The forced label receives its entire zero-atom bin $[p,1]$, where $p=\Pr(Y>0)$, with mass equal to the expected number of forced selections. The actual forced acceptance probability is one.

At an interior cell with $j$ slots and $b$ rejections remaining, the Bellman threshold is at most $j+b-1$ since future reward is at most the full expected sum and the mean is one. Thus for sufficiently large $N$, if $b\le\delta N/2$ then its threshold is below $\delta N$. Every label at such a cell is at least $\Pr(Y>\delta N)\ge h_k/(2N)$. This also bounds $p$ below. Therefore a label $u<q\le h_k/(2N)$ can occur only at cells with $b>\delta N/2$.

## Exact loss before pooling cells

Use unnormalized allocated mass, summing to $rN$. Per unit interior mass of label $u$, compare $\min(q,u)$ to the two contributions after deleting an earlier or a later rejection. Their sum in units of $1/R$ is
$$
 (R-b)\min(q,u)+\min\{q(b-1+u),bu\}.
$$
This follows by counting possible deleted rejections, including the extra possible later rejection following a selection. Summing this expression gives a **lower** bound on the projected coverage in these units. The expression is concave in $u$, so replacing a state's actual cutoff by its distributed labels can only decrease the bound. Taking the minimum after merging state masses can only increase coverage. These facts hold also when a shorter state is forced. Every original forced selection remains forced.

For $q\le p$, the forced labels all exceed $q$, giving original coverage $q$ per unit there. Consequently the integrated original label coverage equals $r B_{N,k}(q)=rN\int\min(q,u)\,d\nu$. At an interior label $u\ge q$, subtracting the displayed expression from $R\min(q,u)$ gives $q(1-u)$. At $u<q$ the result is $[q(1-u)-b(q-u)]^+$. The forced loss is zero. Put $T_t(q)=\Pr(\operatorname{Bin}(t,q)<k)$. By beta tilting, $N\int_q^1(1-u)\,d\nu=R T_N(q)$. The forced interval contributes $rR T_N(p)=k(1-r)$ to this tilted mass by [zero-atom stationarity](../README.md). The increment of the prophet when adding one trial is $qT_n(q)$. Substitution yields
$$
 R(A'(q)-rB_{n,k}(q))
 \ \ge\ k(1-r)q+rR q[T_n(q)-T_N(q)]-E(q),
$$
where $E(q)$ integrates $[q(1-u)-b(q-u)]^+$ over the assigned interior labels $u<q$.

For the small layers under consideration, $b>\delta N/2$ whenever that integrand can contribute. Its value is at most $q$, and it vanishes unless $u\in[q-2q/(\delta N),q]$. The beta density is bounded on $[0,q]$ by $C_kN(Nq)^{k-1}$ by its explicit polynomial formula. Summing all allocated labels in the strip, including the $rN$ mass factor, gives
$$
 E(q)\le C'_k q(Nq)^k .
$$
The tail difference $T_n-T_N$ is nonnegative. Since $1-r$ is bounded below at fixed $k$, choose $0<z_k\le h_k/2$ small enough to absorb the error uniformly whenever $Nq\le z_k$. Zero has equality. This proves the claim. Together with the [upper-layer theorem](deletion-positive-layer.md), it leaves an interval between the scales $1/N$ and $(\log N)/N$ where this projection may still fail.
