# What remains to prove

The [combined learner](code/adaptive.py) always returns an ordinary tree with at most polynomially many leaf occurrences and the required uniform error. The unproved step for the general question is **polynomial total search time without a structural promise**. A model with polynomial query count but exponential computation still misses that requirement. The [lower bound](greedy.pdf) applies to particular output tests. It leaves other strategies available.

## Which gate inputs to try together

The [subset algorithm](subsets.pdf) has two ways to restrict the search on a quotient of the known lists. A count of same-size prime extensions lower bounds the number of cherries in a slot. Rank sets by the product of these prices, separately for each size. Alternatively, cover all pairs occurring in the same row and refine the cover into decision lists. The second search permits any subset of those lists and one further input.

On the [balanced selector](subsets.pdf#page=16) every price is one. For each address a set of $\Theta(\log n)$ positions is pivotal on a single input. Whatever the names of the bits, some such set contains the highest bit, forcing budget $n^{\Omega(\log n)}$ in numeric order. The control search handles every naming in polynomial time.

The two bounds can both be exponential. In [Section 8.1](subsets.pdf#page=23) the positive primes are the cross edges of a complete bipartite graph with one perfect matching removed. All prices are one and a cover must include at least half the positions. An explicit comparison tree has only quadratically many leaves, and the [graph learner](../graph-gates/) can handle that class. This separates parameters. It gives no hardness evidence for the full question.

The [section method](sections.pdf) resolves the earlier difficulty with two surviving inputs. The pair may change arbitrarily, including changes between $y_1\land y_2$ and $y_1\land y_3$. Signed differences discard simulated paths that missed a required position. A price comparison then charges the probes used to locate a relevant pair to the same cost bound as the eventual requests. The method also permits one common connective with longer sections. For triples it has a sufficient sparsity condition. The new paper proves an exponential lower bound for its actual search on the crown example above.

The [weighted hitting-set learner](histories.pdf) removes the sparsity condition on triples of lower-level children. It permits unbounded nesting through marked children when fixing all the others leaves an AND, an OR or a constant on the marked inputs. The latter condition includes a changing pair, and the controls themselves may be entire read-once functions. Under those promises an exclusion can be proved simultaneously on every completion of some artificial answers. The learner computes its hitting sets without access to those answers.

The unresolved step for that method is paying for arbitrary interaction among many children certified at the same scale. At $(x\land Y)\lor z$ the slot $Y$ can be active only at $x=1,z=0$. The two homogeneous assignments to the other slots miss it. The proof can afford to buy lower-level answers when those slots are inexpensive. Applying the same multiplication of costs at every level of a deep formula would not give a fixed polynomial. The [concurrent verification work](literature.md#weighted-hitting-sets-and-related-work) also examines discarding verified prefixes for triples.

## What can be learned from counts

The [exact algorithm](code/count_classes.py) uses groups of interchangeable bits. With $m$ bits and possible thresholds $T$ in a group, put $a=\min T-1$ and $b=m-\max T$. Before any count category is excluded, the first $a+b$ answers can occur in $\binom{a+b}a$ orders with $a$ ones and $b$ zeros. [Theorem 1.1](symmetries.pdf) uses this factor to limit which sets of groups need to be searched. It remains valid when the observed lists make several true groups look like a single one.

For an asymmetric target with only singleton groups this factor is one at every bit. The search sum then gives $4^n$ on $n$ relevant bits. A general result needs a different argument for controlling tests with little or no such contribution. An output-size bound alone would not bound the number of rejected choices.

## Two parameters from unfinished lists

[The certificate paper](certificates.pdf) uses $q=\max_\rho\min_x\operatorname{fbs}(f_\rho,x)$. Choosing the maximum relative frequency in two incomplete lists bounds the number of mistaken predictions by $1+2\lceil q\rceil\lceil\log_2 s\rceil$. This gives a polynomial bound for fixed $q$. For an OR of $w$ disjoint ANDs of width $w$, both corners have a packing of $w$ disjoint sensitive blocks. The [second learner](code/partial_gates.py) handles that case by grouping the variables. Its present scale $(64k)^{2h}$ depends on the height $h$ of the hidden formula and the per-gate bound $k$. The [graph-gate paper](../graph-gates/nested.pdf) removes a height restriction at width two. Extending such a fact to arbitrary fixed gate complexity would still leave the problem of discovering a sufficient decomposition for general targets.

The [incidence method](incidence.pdf) gives one negative leaf per minimal transversal in the terminal recursion. For the threshold at two it may need $n-2$ vertex deletions in either orientation, despite the quadratic comparison size. Conversely, the [padded selector bound](incidence.pdf#page=8) gives a family with two subexponential lists but exponential exact leaf count in the original formula size. It rules out one proposed transfer because both the target-size and uniform-error requirements intervene. No hypothesis on the complexity of SAT is needed for these two obstacles.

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
6. A single subset of a real polynomial term is sometimes insufficient even with no leaf cap. The [paired example](faces.pdf#page=14) has 119 leaves at optimum and no such tree at any size. The stronger search by joint probabilities need not fail there.
7. For any fixed number of masks and inverse-polynomial score threshold, even polynomially many sampling laws chosen independently of the target can fail. [Theorem 1.2](faces.pdf) treats replacement by any assignment on such masks. In the example the score improves if one uses answers to choose a product distribution.

## A sufficient improvement and a limitation

For the partial rank search in Section 3 of [the certificate paper](profiles.pdf), a procedure with $2^{O(r)}\operatorname{poly}(v,n,s,1/\epsilon)$ time, retaining its sound witness and failure guarantees, would suffice. For the unrestricted comparator take $a=s$ and $r=1+\lceil\log_2 s\rceil$. No new size or approximation argument would then be needed. This is an unproved algorithmic condition. A procedure that needs the hidden comparison function or labels outside the allowed oracle interface would not suffice.

For a restricted comparison strategy, the sufficient condition in [Theorem 1.1 of Forgetting tests](restrictions.pdf) still applies. It bounds the sum of the local uniform errors, weighted by the mass of the internal nodes, using overwritten functions on a small number of sets. [Choosing restrictions](faces.pdf) allows the sampling law to depend on the oracle. Every set with a positive joint query score on any face must be an interaction clique. Two nonadjacent positions can be left until last and at most one asked.

The [new theorem](symmetries.pdf) rules out obtaining a general result merely by choosing better faces. It allows every clique and arbitrary changed bits on their union. For each fixed number of cliques, some monotone targets force too much weighted error in every accurate tree of polynomial size. This is true even for the output's own remaining functions. The examples still have efficient exact learners. The argument uses a tolerance that tends to zero. The corresponding constant-error question remains open here.

The [test instructions](code/README.md) give independent recomputation of all split prices and resumption by dimension and row range. The [status audit](literature.md) gives the source and branch baseline for a new literature check.
