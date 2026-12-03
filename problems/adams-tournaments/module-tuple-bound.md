# One fewer vertex suffices for the module matching bound

Let M be a tournament on n vertices. Write hₖ for the number of ordered k-tuples of pairwise vertex-disjoint nonempty directed paths in M, with singleton paths allowed and h₀=1. If k≥3 and n=2k−2, then **hₖ>hₖ₋₁**. Consequently, when the exceptional arcs outside a module have matching number t≥3, module size at least 2t−2 suffices for a strictly decreasing exterior reversal. [Module matching argument](module-matching.md)

## Exact multiplicity of an inverse

Take an ordered (k−1)-tuple and mark any vertex other than one of its k−1 path starts. There are n−k+1 choices. Append an unused marked vertex as a singleton last path. For a used mark, split its path immediately before that vertex.

For an output (P₁,…,Pₖ), its exact number of preimages equals the indicator that Pₖ is a singleton plus the number of indices i<k for which the end of Pᵢ beats the beginning of Pᵢ₊₁. Removing the last singleton recovers its mark. Joining adjacent paths recovers the start of the second path as the mark. These inverse operations produce distinct marked inputs.

Fix an *unordered* collection of k paths. Write ℓ for its number of singleton paths and D for the number of ordered pairs of distinct paths (P,Q) whose last vertex of P fails to beat the first vertex of Q. Every ordering of the collection has equal weight in hₖ. A given directed pair occurs consecutively in its specified order in (k−1)! of the k! orderings. The fraction with a last singleton is ℓ/k. Therefore the exact average inverse multiplicity for this collection is

$$k-1+\frac{\ell-D}{k}.$$

For every pair of singletons exactly one order fails the joining test. Thus D≥ℓ(ℓ−1)/2. When ℓ≥3 this already gives mean multiplicity at most k−1.

## The collections with exactly two singletons

At n=2k−2 every collection has ℓ≥2, since its paths occupy at least ℓ+2(k−ℓ) vertices. If ℓ=2, equality in this bound is forced. The collection covers all n vertices and has k−2 paths of two vertices each. Such collections correspond bijectively to partitions into two singletons and k−2 unordered pairs: each pair admits exactly one directed path using its two vertices.

Choose a uniform partition of this form, then one of its 2(k−2) singleton/pair combinations uniformly. Its three vertices form a uniform three-element subset, with each of the three equally likely to be the singleton. This follows by permutation symmetry of the *partitions*, independently of any symmetry of the tournament.

At least half the triples in any tournament of order n≥4 are transitive. In a four-vertex set the number of transitive triples is the sum of the binomial coefficients C(d,2) over its four internal outdegrees. The sum counts the unique source of each transitive triple. The degrees sum to six, and the sum of C(d,2) is minimized by the balanced list (1,1,2,2), giving at least two. Double counting triples inside four-element sets proves the fraction bound for all n≥4.

In a transitive triple the two-vertex path points from the higher to the lower vertex in its pair. If the singleton is the middle vertex of the triple, neither possible directed join with the path is valid. If the singleton is an extreme vertex, exactly one possible join is invalid. Thus the mean number of failed joins contributed by the singleton/pair combination in a transitive triple is 4/3. In a directed triangle both joins succeed. Each of the 2(k−2) combinations therefore contributes at least 2/3 failed joins on average. These failures concern distinct ordered pairs of paths. In addition the two singleton paths always contribute one failure between them. Across the ℓ=2 class this proves

$$\mathbb E[D]\ \ge\ 1+\frac{4(k-2)}{3}\ >\ 2.$$

The ℓ=2 class is nonempty, and every unordered collection has the same k! orderings. The overall mean multiplicity is thus strictly below k−1. Summing the exact multiplicities gives (n−k+1)hₖ₋₁ from the marked inputs. Since n−k+1=k−1, we obtain (k−1)hₖ₋₁<(k−1)hₖ.

## Consequence and finite control

For n≥2k−1 the original inverse bound k gives hₖ≥hₖ₋₁. At n=2t−2 with t≥3 this handles all k<t, and the theorem above handles k=t. The module matching argument now applies through the entire range. The exception at t=2 is genuine for the tuple inequality: on two vertices h₁=3 and h₂=2.

For t≥3 a proper module of a strong counterexample would satisfy |M|≤2t−3≤|T|−|M|−3. For t≤2 the original matching bound instead gives |M|≤2. Since any counterexample has order at least twelve by the [finite census](eleven-degree-full.md), the bound |M|≤floor((|T|−3)/2) follows in either case. In particular, through order 22 any proper module of a counterexample would be transitive by the [nontransitive-module exclusion](module-bound.md).

Run `python3 module-tuple-bound.py` to reproduce the [finite control](module-tuple-bound.txt). The program counts tuples directly by concatenating their paths into a word of distinct vertices and placing k−1 cuts. A backward step forces a cut, and all remaining cut positions can be chosen freely. The program fixes the arcs along the labeled order to point forward, which covers a labeling of every tournament since every tournament has a directed Hamilton path. The minimum hₖ−hₖ₋₁ at n=2,4,6 is respectively −1, 2 and 780.

Averaging failed joins between [all short paths](module-short-paths.md) gives the further sufficient size (√8−1)t, improving this bound for large matching number.
