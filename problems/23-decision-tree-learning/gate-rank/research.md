# What remains to prove

The [combined learner](code/adaptive.py) always returns an ordinary tree with at most polynomially many leaf occurrences and the required uniform error. The unproved step for the general question is **polynomial total search time without a structural promise**. A model with polynomial query count but exponential computation still misses that requirement. The [lower bound](greedy.pdf) applies to particular output tests. It leaves other strategies available.

## Where the time goes

Let $s$ be the supplied leaf bound and $L$ the minimum. In the [certificate method](profiles.pdf), the upper search only retains pairs of subsets of short witnesses. It is the lower search that can try too many tests. With $a$ possible exceptions of one sign and $D=\lceil\log_2(64s/\epsilon)\rceil$, the lower list can use $v\le aD$ bits. The rank bound is at most $1+\lceil\log_2 a\rceil$ for $a>0$. The resulting $(4(v+1)^2)^{r+1}$ bound at rank $r$ can be superpolynomial. The output tree itself pays for just one selected split at a time.

For the [formula method](monotone.pdf), the coverage test and strategy table are exponential in the number of classes at a gate. The obstruction procedures can also encounter too many disjoint groups of genuine raw coordinates. The particular hidden tree can avoid some of these groups on some paths. Charging all disjoint obstructions ignores that fact.

The [method of representatives](restrictions.pdf) approximates $f_\pi$ by $f_\rho$ on the original cube. Both functions overwrite the indicated bits. For the exact algorithm, the number $M$ of subsets of monomials can be very large even for a disjunction, and the number of sets in a union matters. At eight bits the [counterexample](code/evidence/shadow_extra.jsonl) has minimum 29 but costs 39 if each internal residual must be described by one subset. The allowed polynomial size increase matters here.

## A family to test

The [companion paper, Proposition 10.2](https://github.com/nazeeh111/open-mathematics/blob/84c844b4d4a9349fe576383e7245f2746b80c17b/problems/23-decision-tree-learning/hierarchies/substitution.pdf) takes an even $m\ge6$ and a bipartite graph on $x_i,y_i$, indices modulo $m$, with all cross edges except $x_i y_i$ and $x_i y_{i+1}$. The target accepts when two endpoints of an edge are one. The paper gives an $O(m^2)$-leaf tree and proves there is no proper module on two or more relevant variables.

This example also stresses the bounds here.

* All neighborhoods are different within each side, and no cross transposition preserves the graph. For the latter, a neighbor distinct from the swapped vertices would turn an edge into a same-side pair. Thus a reduced single gate has $2m$ classes.
* Each pair $x_i,y_{i+2}$ realizes AND by zeroing the exterior and OR by additionally setting $x_{i+3},y_{i+3}$ to one. These give a matching of size $m$. For even $i$ the four variables $x_i,x_{i+1},y_{i+3},y_{i+4}$ induce complete bipartite graphs with two vertices on each side. These are $m/2$ disjoint obstructions. Both counts survive the module exclusions below class budget $2m$.
* Every root has positive-prime increment $2(m-2)$. Indeed, on setting $x_i=1$ its neighbors become singleton terms. The terms on its two nonneighbors, $m-2$ per nonneighbor, remain prime in both cofactors. All other positive primes contribute exactly once. The other side of the graph is symmetric, and the negative-prime increment is nonnegative. Thus $L-H\ge2(m-2)$.

These are limitations of parameter bounds. There is no lower bound on the running time of the actual implementation here. In particular, after a first one on the $x$ side, a scan of its $y$ neighbors either succeeds or leaves only two $y$ bits to check before one further disjunction. This example has rank at most five. Predict zero until a first one appears on the first side and during the neighbor scan. Allow a mistake on each of the next two bits and one more in the final scan. A [direct test](code/verify_bipartite.py) checks the structural claims for $m=6,8$. Using an empty family of signatures, rank five and only membership access, the one-label terminal search returned a 441-leaf tree with zero errors on the 4,096 inputs at $m=6$. The test supplies the rank bound. The [record](code/evidence/bipartite.jsonl) also counts search calls discarded during fitting.

## Rejected shortcuts

1. A restriction outside the comparator tree need not lift its primes to global primes. For $x_1\lor(x_2\land x_3)$ pinning the second bit high gives a residual positive singleton on the first bit. Adjoining the pin is redundant.
2. Testing only an early failed lift can miss a later witness. [A five-bit regression](code/evidence/lifted_extra.jsonl) distinguishes this issue from a promise bounding all failures. The [rank variant](code/rank_lifts.py) makes the latter assumption at actual comparator prefixes.
3. A zero increase in the extremal count does not suffice to choose a root, and minimizing that increase can be strictly suboptimal. Even restricting attention to undominated variables can exclude the unique optimum. [The six-bit census](code/evidence/census.jsonl) and [seven-bit example](code/evidence/dominance.jsonl) concern optimal size. They do not bound a polynomial approximation.
4. Choosing a variable of high influence, even with access to short certificates and some tests outside both rules, is obstructed by the [recursive example](greedy.pdf). The actual prefix distribution, per-path exception count and additive slack matter.
5. An actual prefix need not lie in a bounded union of sets that every exact tree sometimes reads together. At every fixed $0<\epsilon<1/2$ [Theorem 1.3](restrictions.pdf) forces a growing number on a constant fraction of inputs, even allowing arbitrary computation. Its examples admit polynomial-time exact learning with just one such set per remaining function.

## Two sufficient improvements

For the partial rank search in Section 3 of [the certificate paper](profiles.pdf), a procedure with $2^{O(r)}\operatorname{poly}(v,n,s,1/\epsilon)$ time, retaining its sound witness and failure guarantees, would suffice. For the unrestricted comparator take $a=s$ and $r=1+\lceil\log_2 s\rceil$. No new size or approximation argument would then be needed. This is an unproved algorithmic condition. A procedure that needs the hidden comparison function or labels outside the allowed oracle interface would not suffice.

For an alternative take $q(S)$ to be the minimum uniform probability of inspecting every bit of $S$ in an exact tree. By [Theorem 1.1](restrictions.pdf), a sufficient condition is a comparison tree whose truncation has representatives using at most $k$ sets each with $q(S)\ge\tau$, with $\sum_v 2^{-\mathrm{depth}(v)}\Pr[f_{\pi_v}\ne f_{\rho_v}]\le\epsilon/4$ over internal nodes and $(2s/\tau)^{O(k)}$ polynomial in $n,s,1/\epsilon$. Neither the tree nor these representatives need be supplied. A successful trial can be recognized even if an earlier guess is too small. The number of **actual** questions in the comparison tree can exceed the number of coordinates retained. The missing step is to derive such a comparison, or a different efficiently searchable family, from the size promise alone.

The [test instructions](code/README.md) give independent recomputation of all split prices and resumption by dimension and row range. The [status audit](literature.md) gives the source and branch baseline for a new literature check.
