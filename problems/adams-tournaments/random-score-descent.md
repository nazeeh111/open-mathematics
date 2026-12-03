# Simultaneous descent at all lengths in a uniform random tournament

Orient all pairs independently and fairly. For every fixed A>0, with probability at least 1−O_A(n^(−A)), a fraction 1/2+O(n^(−1/7)) of all edges **strictly decrease the number of simple directed cycles at every individual length from 3 to n** when reversed. A fraction 1/2+O(n^(−1/7)) strictly increase every length. In particular the probability of obtaining a counterexample to the all-length tournament conjecture is smaller than every fixed inverse power of n asymptotically. This addresses the uniform ensemble and leaves exceptional tournaments open.

The calculation uses the orthogonal expansion of cycle counts on independent edge signs. Janson studied the distribution of the Hamilton cycle count in the random tournament. Here the quantity requiring simultaneous control is the change on reversing one edge at each length. [Janson, *Hamilton cycles in a random tournament*](https://doi.org/10.1002/rsa.3240060209)

## Exact expansion and the degree prediction

Use signs K_ij=1 for i → j and −1 for j → i, so the independent coordinates are K_ij for i<j. Products of these coordinates over edge subsets F are the orthonormal Walsh characters. Let C_l count l-cycles once up to rotation. Expand each potential directed cycle as 2^(−l) times the product over its steps i,j of (1+K_ij). Only edge sets contained in an undirected simple l-cycle can occur. A nonempty proper subset of such a cycle consists of r disjoint nonempty paths of total edge count s. Orienting each path in either direction gives exact cancellation if any path has odd length. Otherwise the coefficient has a fixed sign prescribed by traversing each path, independent of which direction is chosen, and absolute value
$$
 2^{r-l}{n-s-r\choose l-s-r}(l-s-1)! .
$$
It is zero for l<s+r. Choose the additional vertices, compress the paths into oriented blocks, and cyclically order the l−s resulting objects. This counts each possible directed traversal once. If F itself is a full l-cycle its coefficient vanishes for odd l and has magnitude 2^(1−l) for even l. The two traversals then have the same sign.

For any fixed pair e let Δ_l be the change from its reversal. On the realization where e points from u to v put D=d⁺(u)−d⁺(v)−1, and define
$$ a_l=2^{1-l}(n-3)!/(n-l)! . $$
Reversal subtracts twice the original Walsh terms whose supports contain e. The contribution of all two-edge paths is exactly 4a_l D: at each exterior vertex w the two products along the paths through e sum to K_wu+K_vw before reversal. In particular Δ₃=D. We show that for each fixed real p≥2, with a constant independent of n and e,
$$
 \left\|\max_{3\le l\le n}\left|\Delta_l/(4a_l)-D\right|\right\|_p\le C_p .
$$

## Bounding all remaining supports at once

For each s≥4 and r, group the even-path forests containing e into **one** polynomial by summing their Walsh characters with the traversal signs. This polynomial is independent of l. Only its scalar multiplier changes with l. Set q=n−s. The coefficient magnitude divided by a_l is bounded by
$$ 2^{r-1}(q-1)!/(n-3)! . $$
In fact the remaining factor relative to this bound is (q−r) falling (n−l) divided by (q−1) falling (n−l), at every feasible l. All factors are nonnegative.

The total number of such forests containing the prescribed edge is
$$
 \frac{2s}{n(n-1)}\frac{(n)_{s+r}}{2^r r!}{s/2-1\choose r-1},
$$
with (n)_j denoting a falling factorial. Order and orient the components, choose their even lengths as a composition of s/2, and place distinct labels on them. Then remove the component order and directions. The prefactor counts the proportion containing e by symmetry. Multiplying the count by the squared coefficient bound gives, up to an absolute constant, at most
$$
 \frac{s2^r}{r!}{s/2-1\choose r-1}
 \frac{(n-2)(q-1)_{r-1}}{(n-3)_{s-2}}
 \ \le\ 2\frac{s2^r}{r!(s-r-2)!}{s/2-1\choose r-1}.
$$
Indeed the last r−1 denominator factors dominate the numerator falling factorial. In the remaining denominator the first factor absorbs n−2 up to a factor two, and the rest dominate (s−r−2)!. Feasible forests have r≤s/2 and n≥s+r. Orthogonality makes the square root of this bound an upper bound on the L² norm of the scaled group, simultaneously for the largest admissible multiplier.

An even full-cycle support of size s appears only at length s. There are (n−2)_(s−2) such undirected cycles through e, and its normalized coefficient magnitude is (n−s)!/(n−3)!. Their squared mass is at most 2/(s−4)! by the same falling-factorial bound. These groups and the forest groups cover all remainders (the reversal and normalization contribute only an absolute factor).

The cube hypercontractive inequality bounds the Lᵖ norm of a degree-s polynomial by (p−1)^(s/2) times its L² norm. For fixed p the sum of the resulting bounds over the groups is finite: the binomial and power factors grow at most exponentially in s, while (s−r−2)!≥(s/2−2)!. There are at most s choices of r per s. Bound the maximum over lengths pointwise by the sum of absolute group polynomials times their individual largest multipliers and use the triangle inequality in Lᵖ. This proves the displayed uniform moment bound without paying a factor n for the different lengths. [Hypercontractive inequality, O'Donnell's lecture notes](https://www.cs.cmu.edu/~odonnell/papers/Analysis-of-Boolean-Functions-by-Ryan-ODonnell.pdf)

## Fraction of edges with each sign

By Markov's inequality and a union bound over all pairs, with probability 1−O_A(n^(−A)) every pair has normalized error at most n^(1/3) simultaneously at all lengths: choose a fixed p>3(A+2). Consequently every edge with D<−n^(1/3) strictly decreases every length, and each with D>n^(1/3) strictly increases every length.

Partition all but O(nk) pairs into fixed groups of k=floor(n^(1/3)) disjoint pairs each. Greedily remove matchings of size k until none remain; the endpoints of a maximal matching then cover the leftovers. For one group condition on the tournament among its 2k endpoints. The D values on the group are conditionally independent: after the conditioned edges are fixed they use disjoint sets of independent exterior edges. Each D is an integer shift of magnitude at most 2k of a binomial variable with 2(n−2k) fair trials centered at n−2k. The orientation selecting tail and head is already fixed. The maximal point mass of this symmetric binomial is O(n^(−1/2)) by the central binomial estimate. Therefore the probability of either prescribed extreme sign D<−n^(1/3) or D>n^(1/3) is 1/2+O(n^(−1/6)), uniformly in the conditioning.

Hoeffding's inequality bounds the probability that the corresponding fraction in this group differs from its conditional mean by more than n^(−1/7) by 2 exp(−2k n^(−2/7)). This is superpolynomially small even after summing over both signs and all groups. Leftovers have fraction O(k/n). Thus each extreme sign accounts for at least 1/2−O(n^(−1/7)) of all arcs. The two classes of strict simultaneous changes are disjoint, giving the corresponding upper bounds as well.

The [exact check](random-score-fourier.py) enumerates cycle counts by least-vertex rooting on every labeled tournament through order six, applies a fast Walsh transform, and compares every signed coefficient at every cycle length with the independent forest/cycle formula. It also counts strict simultaneous decreases for a fixed pair directly. Run `python3 random-score-fourier.py | diff - random-score-fourier.txt`. [Transcript](random-score-fourier.txt)

## Resilience to a growing number of arbitrary edge changes

For each fixed tolerance ε>0 there is c_ε>0 such that, except on an event of probability exp(−Ω_ε(n^(1/4))), **every** tournament obtained from the sampled one by changing up to c_ε n^(1/4)/log n edges still has a fraction within ε of one half of simultaneous decreasing edges, and likewise for increasing edges. The changes may be chosen after seeing the tournament.

To quantify the moment estimate, keep the n dependence in the falling factorial. For 0≤j≤n−3 the geometric mean of the top j numbers in 1,…,n−3 is at least that of all n−3 numbers, giving (n−3)_j≥((n−3)/e)^j (with the empty product treated separately). In the forest mass bound after cancellation, keep the factor (n−2)/(n−3)_(s−r−1). This gives a squared group bound C^s n^(r+2−s)≤C^s n^(−(s−4)/2) for an absolute C. For the full-cycle groups the same calculation gives C^s n^(−(s−4)). Thus the Lᵖ bounds on all degree-s groups combined, absorbing the number of groups into the exponential constant, are at most C₁^s p²(p²/n)^((s−4)/4). For 2≤p≤c√n with c sufficiently small their sum is at most C₂p². This applies to the maximum normalized error over lengths at a fixed pair.

Take h=δ√n, where δ>0 is small compared to ε. Applying Markov with p a small constant times √h, then taking a union over all edges, shows that all normalized errors are ≤h except with probability exp(−Ω_δ(n^(1/4))). Repeat the matching argument with k=floor(δ√n); the uniform conditional bias for D<−h or D>h is O(δ). Take δ sufficiently small that this bias and the negligible leftover fraction together are below ε/2. Hoeffding at fixed tolerance ε/2 has failure exp(−Ω_ε(√n)) after the union over groups. This gives the stated exceptional probability before any changes. Each specified set of reversals preserves the uniform input distribution. Summing the failure bound over at most (1+n²) raised to the reversal budget choices proves the simultaneous, adversarial version on decreasing c_ε if needed.
