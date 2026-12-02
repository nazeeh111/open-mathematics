# Component exclusions at higher powers of two

At size 16, if every connected component of the stable-pair graph has at most eleven men, the profile has **at most 195,024 stable matchings**, strictly below the Irving–Leather construction's 195,472. At every size 2^k with k ≥ 4, if every component has at most nine men, the count is strictly below a_k. Thus a potential excess-count profile needs a component of at least twelve men at size 16, and at least ten men at each larger power of two. These conditions concern exact finite sizes.

The stable-pair graph joins an agent to every partner they have in some stable matching. Every connected component has equally many men and women, because any stable perfect matching matches its vertices internally. Restricting such a matching to a component gives a stable matching for the complete rankings restricted to its vertices. A local blocking pair would still block globally. The tuple of restrictions determines the original matching. Consequently component sizes j₁,…,jₜ give the upper bound ∏ M(jᵢ), regardless of possible intercomponent comparisons.

## Order-seven certificate

We use M(7) ≤ 131, for which the [replay](component-powers.py) checks all necessary three-chain covers. There are at most 21 rotations on seven men since each rotation consumes at least two of at most 7·6 partner changes. Width is at most three because incomparable rotations occupy disjoint sets of at least two men. For three or more rotations, split a chain cover if needed to obtain three nonempty chains. Fewer rotations give at most four antichains.

The search reuses the [reviewed width-three algorithm](sparse-width3.md) with two changes. First, an incomparable family of chain segments can occupy at most seven men in total. The prior certified segment-size lower bounds still apply, including the six-rotation test on four men. Second, the number of antichains containing a specified rotation x is at most 16. Such antichains correspond to antichains in the subposet incomparable with x. That subposet is order-convex and can occur consecutively in a linear extension, following the predecessors of x and x itself. No man participating in x moves during this segment. Its exchanges on at most five men use their own current partners, and their shared-man precedence relations are unchanged by convexity. The resulting history has at most 16 ideals by the five-person maximum. The [seven-person patch](component-powers-seven.patch) applies this fibre cap and the seven-person budget to the existing search.

The chain product (u+1)(v+1)(w+1) handles all sorted positive triples with product at most 131. Exhaustion of the other 174 triples, with total chain length at most 21, closed 584,966 branch nodes. The certificate records only an upper bound. A separate order-seven computation claiming the exact value 85 is cited by the [small-order survey, §1.2](https://arxiv.org/html/2611.06604v1). Our inequalities use the replayed 131 bound.

## Component arithmetic

Use the size caps 1, 2, 3, 10, 16, 48, 131, 394, 1485, 4063 and 11155, in order from one through eleven. The first six use the small-order results including the [size-six certificate](https://hexagonmath.org/2610.00262v2). Size eight uses the project's [reviewed unrestricted upper bound](sparse-upper.md). Sizes nine through eleven follow from the finite-degree bound exp(j·Σ_{i=1}^{j−1}hᵢ) of [Ghorbani and Mnich, Theorem 1 and Table 2](https://arxiv.org/html/2611.06494v1). At size seven that estimate alone gives 201. The script checks the floors by rational Taylor series with a geometric upper bound on the tail.

Given caps bⱼ through j=h, set F(0)=1 and F(n)=max_{1≤j≤min(h,n)} bⱼF(n−j). This covers every component partition and can overestimate each product. For h=11 at n=16, the largest bound comes from 10+6 and is 4063·48=195024. The competing 9+7 gives 1485·131=194535.

At every power of two from 16 onward, the weaker exclusion for components up to eight follows already with M(7) ≤ 201 and M(8) ≤ 394. Direct integer comparison gives bⱼ¹⁶ < a₄ʲ for all j≤8. Also a₁ ≥ a₀², and whenever aₖ₊₁ ≥ aₖ² the recurrence gives aₖ₊₂ ≥ aₖ₊₁². Raising the eight strict inequalities to successive powers of two propagates them. Multiplication over a partition and taking the common root proves the strict bound on its product.

To include size nine, use the sharper seven-person cap. For k=4,5,6 the partition recurrence gives respectively 194535, 52396146000 and 15925210280254586953125. Each lies strictly below the corresponding construction count. At k=7 the script verifies bⱼ¹²⁸ < a₇ʲ for every j≤9. The same squaring argument proves the exclusion at every larger power of two.

Run `python3 component-powers.py` from this directory with a C++17 compiler and POSIX `patch`. Compare its output with the [recorded result](component-powers.txt).

[Lean verification](lean/ComponentPowers.md) covers the integer recurrence, bounds for partitions of sixteen, and the all-power product inequality, conditional on the individual market caps proved or cited above.
