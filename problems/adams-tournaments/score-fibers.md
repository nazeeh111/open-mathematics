# Descent in a fixed labeled score sequence

**Theorem.** Fix the outdegree of each labeled vertex of a tournament of order n and take the uniform distribution over its realizations. Fix any two distinct vertices with equal prescribed outdegree. Reversing their common edge decreases the total simple directed cycle count in a fraction at least

$$\frac12+\frac{1}{2(n-2)}$$

of all realizations (n≥3). The mean change is at most −1. The mean change at each separate length is nonpositive. In a nontransitive tournament some two vertices have equal score: if the scores are all distinct they are precisely 0 through n−1, and recursively removing the sink gives a transitive ordering. Thus this conclusion applies to *every* nontransitive score sequence. It gives a statement about a uniform class, not a descending-edge guarantee for each member.

## The weighted comparison

Condition first on u → v and on the entire tournament R outside u,v. Fix which exterior vertices both endpoints beat, which beat both endpoints, and the set S of exterior vertices at which they disagree. The only remaining choice assigns each vertex of S to the shortcuts C (u → z → v) or the returns S minus C (v → z → u). Equal outdegrees force |S|=2k+1 and |C|=k for some k≥0. Conversely every k-subset produces a realization in the conditional class: degrees outside the pair stay fixed because each member of S beats exactly one of the two endpoints. This also explains why no assumption about independent edges is required.

Write p and q for the two vectors of outgoing indicators into R. For the count at length L let K count all simple (L−3)-edge paths in R between each ordered pair, with the identity at length zero. For the total sum these matrices over L. The change is pᵀK(1−q)−qᵀK(1−p), by listing the unique ordered interior after cutting a changed cycle at its distinguished edge. With m=(p+q)/2, the change is the sum over C minus the sum over its complement in S, where the weight column is

$$w=K(1-m)+K^Tm.$$

Indeed this follows by expanding the preceding difference against p−q. The weights are nonnegative and fixed throughout the conditional class, since m is fixed. At length three every weight is one; therefore every all-length weight is at least one. This is the [vertex-deletion identity](endpoint-weights.md) expressed on the conditional class.

For a uniform k-subset, each z in S is a shortcut with probability k/(2k+1). The mean change in the class is exactly minus the average weight over S. This proves the total and lengthwise mean inequalities. Conditioning on the opposite orientation of the initially fixed pair gives the same conclusions.

The calculation also determines the expectation at unequal prescribed scores. Condition on u → v and let c,r count its shortcuts and returns. The fixed difference c−r=d(u)−d(v)−1 equals its triangle-count change. Conditional on the same frozen data as above, the all-length mean is (c−r) times the average weight over S whenever S is nonempty. Consequently, even after averaging over all frozen data, the sign of the all-length mean equals the sign of d(u)−d(v)−1. If S is empty the change is zero. At each single length the mean has the same weak sign. All these averages are over realizations conditioned on the orientation of the chosen pair.

## Frequency of strict descent

For total counts, two disjoint k-subsets cannot both have nonnegative change. Otherwise their weights would both be at least half the total weight of S, despite leaving a positive-weight vertex uncovered. In a uniformly random cyclic ordering of S consider its 2k+1 intervals of length k, assuming k≥1. The disjointness graph on these intervals is a cycle: each starting position is joined to those at offsets ±k, and k is coprime to 2k+1. At most k intervals can have nonnegative change. Each k-subset is equally likely to be an interval. Hence at least (k+1)/(2k+1) of the realizations in this conditional class have a strict descent at the specified pair. When k=0 the reversal always decreases the total. Since 2k+1≤n−2, averaging over classes proves the stated bound.

For a regular tournament score sequence this also bounds the mean *number* of decreasing edges below by the displayed fraction times the number of edges. One can witness strict negativity of the lengthwise mean at every feasible length in this ensemble: in the regular carousel choose endpoints at maximum clockwise step. Deleting them leaves a smaller regular carousel and the edge has strictly negative change at every length by the complementary-pair comparison. Thus the corresponding conditional class has a positive weight somewhere at each length. No other conditional class has positive mean. An unfavorable lengthwise average within a particular regular tournament is consistent with this score-class result.

The [finite check](score_fibers.py) independently recounts cycles in every labeled tournament of order five before and after each equal-score pair flip. It groups by labeled scores and pair and checks the frequency and all mean inequalities.

## What the majority does and does not force

The conditional fraction (k+1)/(2k+1) can be attained with actual tournament weights. Fix k≥1 and s=2k+1. Take R transitive on positions 0 through m−1, edges forward, with S the first s positions. Make every other position beat both u and v. For i in S, as m grows its all-length weight divided by 2^(m−1) tends to 2^(−i). Indeed the row contribution from endpoints j≥s is the sum of 2^(j−i−1); all remaining row and column contributions depend only on s. Since the sum of the limiting weights at 1 through s−1 is strictly below the weight at 0, the same strict inequality holds for all sufficiently large m. The nondecreasing choices are exactly the k-subsets containing 0, a fraction k/s. These realizations are strong: the two pivots and S communicate through the shortcuts and returns, and every suffix vertex is reached from S and beats both pivots. This demonstrates sharpness for the conditional class. It does not assert sharpness for an entire labeled score class.

A direct example also rules out a deterministic equal-score selection rule. On eight vertices with outgoing masks (8,73,3,132,111,143,45,87), the only equal-score arcs are 3 → 2 and 5 → 7. Reversing either increases the total from 89 to 91. Reversing 3 → 7 instead removes a net 68 cycles. In its 560 labeled score realizations, each equal-score pair gives descent in 536 cases and has mean change −19.5. Four realizations give no equal-score descent. The [class enumerator](score-fiber-example.py) generates the prescribed row degrees vertex by vertex and recounts cycles after each reversal. [Exact census](score-fiber-example.txt)
