# Certified accuracy for a search across finite horizons

For fixed $k,n$, let $v_G$ be the optimum of the word game restricted to a finite set $G$ of positive rational quantiles. It is a rational linear-program value. Given rational $0<e<1$ and $n>1$, use a first grid point
$$g_1=\min(1,2e/(n-1)),$$
then iterate $g_{i+1}=\min(1,g_i/(1-e))$ up to one. Then
$$(1-e)v_G\ \le\ \mathrm{val}(k,n)\ \le\ v_G.$$
The right inequality follows from relaxing inequalities. For the lower bound fix a grid-optimal distribution and a comparator. Write its nonnegative affine cut as $L(q)=h+cq$, where $c=k-h+\mathbb E J\ge0$. For $q\le g_1$, $L(q)\ge(q/g_1)L(g_1)$. The prophet count obeys
$$B_n(q)\le nq,\qquad B_n(g_1)\ge 1-(1-g_1)^n\ge n g_1-\binom n2 g_1^2.$$
The last inequality is the first two inclusion-exclusion terms for at least one hit. Hence $L(q)\ge (1-e)v_G B_n(q)$. For $g_i\le q\le g_{i+1}$, monotonicity of $L$ and concavity of $B_n$ give
$$
L(q)\ge L(g_i)\ge v_G B_n(g_i)\ge v_G(g_i/q)B_n(q)\ge (1-e)v_G B_n(q).
$$
This controls the origin and all between-grid quantiles. The number of points is at most $1+\lceil \log(1/g_1)/[-\log(1-e)]\rceil$.

The grid program has a representation of size polynomial in $n,k,|G|$. Use horizontal and vertical edge flows for the distribution over decision paths. Probabilities such as $\Pr(t_j(W)<t)$ and $\Pr(u_l(W)<t)$ are sums of flows on edges completing the corresponding selection or rejection before time $t$. For each $q\in G$ introduce a vertex potential on the comparator rectangle with initial value $kq$. Require the successor potential to be at most the predecessor plus the associated edge cost from the shortest-path calculation in [the exact algorithm](README.md#reproducible-checks-and-adjacent-comparison). Require the terminal potential to be at least $rB_n(q)$. These linear inequalities impose every comparator constraint. Conversely, shortest distances from the initial vertex satisfy all potential inequalities whenever the comparator constraints hold. A rational feasible solution certifies a lower bound after the explicit relative correction. Rational dual weights on comparator words and grid points certify an upper bound by maximizing their sum over decision words, another path calculation.

For any specified finite pair with *unequal* worst-case values, exact grid optimization with $e$ tending to zero eventually gives disjoint rigorous intervals. Enumerating pairs and refining their grids in parallel would eventually certify any strict violation, if one exists. The program provides neither a universal finite cutoff nor a stopping rule for an equality at a chosen pair. Exact decision for a fixed pair including equality also follows from the separate [compact semialgebraic formulation](../compact.md).
