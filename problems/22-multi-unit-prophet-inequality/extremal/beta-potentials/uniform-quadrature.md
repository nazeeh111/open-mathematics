# Finite LP bounds with a horizon-uniform integration error

The [concave Bellman program](README.md) has two finite linear approximations whose reciprocal-value bounds have separation at most $36\cdot2^k4^{-h}$, for each integer $h\ge1$ and **every** $n>k$. The number of beta integration cells is at most $2^{h+1}-1$, independently of $n$. The Bellman rectangle still has $k(n-k)$ interior cells.

Use the feasible potential polytope with root one, and write $K$ for its envelope of affine functions. It is concave and nondecreasing. All slopes are in $[0,1]$ because every potential is in $[0,1]$. Consequently $K$ is a constant plus a nonnegative mixture of hinges $\min(p,t)$ of total weight at most one: take the slope drops at each breakpoint and the final slope at $t=1$.

Partition $[0,1]$ into intervals. In a cell $[a,b]$ of beta mass $w$ and conditional mean $u$, replace its conditional law either by the point $u$, or by the two endpoints with weights giving mean $u$. Jensen brackets the true integral between the endpoint and midpoint-in-mean evaluations. For a hinge whose knot is outside this cell the two values agree. For a knot in the cell the largest discrepancy, attained at knot $u$, is
$$
 w\frac{(u-a)(b-u)}{b-a}.
$$
This follows by evaluating the two affine pieces in the knot. Thus the difference for a given envelope is bounded by the **largest** of these quantities over cells. Multiply by $n$ for the reciprocal objective. The same difference bound holds for the maxima of the two quadrature objectives since it holds uniformly over the common polytope. Both maxima are finite linear programs: at each quadrature point insert a variable bounded above by every envelope line and maximize their nonnegative weighted sum. Rational cell endpoints give rational masses and conditional means by the beta CDF and first-moment formulas.

To choose the cells, use $x=np$ and let $X=nU$. Its density on $0<x<n$ equals
$$
 (1-1/n)\Pr(\operatorname{Bin}(n-2,x/n)=k-1)\le 2^k e^{-x/6}.
$$
For $n\ge3$ bound the point probability by $2^{k-1}\mathbb E2^{-\operatorname{Bin}(n-2,x/n)}\le2^{k-1}e^{-(n-2)x/(2n)}$. For $n=2$, $k=1$ and the uniform density on $[0,2]$ satisfies the same estimate. Extend the density by zero outside its support.

Split each band $[12j,12(j+1)]$, $0\le j<h$, into $2^{h-j}$ equal intervals, truncating at $n$ and omitting empty intervals. Use a single remaining tail cell if $n>12h$. In the $x$ coordinate the hinge error displayed above already includes the multiplier $n$. A cell of length $d$ has error at most $d^2\sup f_X/4$. In band $j$, $e^{-2j}\le4^{-j}$ and $d\le12\cdot2^{j-h}$, so its error is at most $36\cdot2^k4^{-h}$. On the tail cell use $w(u_x-12h)$ instead, where $u_x$ is the conditional mean of $X$. The bound is at most
$$
 \int_{12h}^\infty (x-12h)2^k e^{-x/6}\,dx
 =36\cdot 2^k e^{-2h}\le36\cdot2^k4^{-h}.
$$
Dividing the cell endpoints by $n$ produces a rational partition in $p$. Refining $h$ splits the previous cells, so the lower objectives increase and the upper objectives decrease. The announced gap concerns the reciprocal $1/\operatorname{val}$. For the ratio itself the gap is no larger: both LP optima are at least one, as the deterministic unit-reward law normalized to root one gives the feasible array $V_{j,b}=j/k$ and linear envelope $p/k$ with objective one.

Thus any nonzero adjacent gap can be detected by solving sufficiently fine rational LPs at the two horizons. The bound controls approximation error; it supplies no universal lower bound on the absolute size of an adjacent gap. The [Lean proof](occupancy-lean/README.md) checks the hinge chord-error inequality; the density, partition and LP arguments are proved above.
