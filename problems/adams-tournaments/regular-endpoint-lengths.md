# A growing range of decreasing lengths for a complementary pair

Let R be a regular tournament on n = 2d+1 vertices. Add u → v so that u beats X of size d and v beats Y = V(R) minus X, and their other cross-arcs have the opposite directions. The extension is regular. Write Δₖ for the change in the number of cycles of length k+3 when reversing u → v.

**Theorem.** For d ≥ 2 each feasible length from three through seven strictly decreases. Moreover, uniformly over the base and the partition, Δₖ/dᵏ ≤ −1/4 + o(1) as n tends to infinity for 0 ≤ k ≤ n^(1/4). For k = o(n^(1/4)) the upper bound improves to −1/2 + o(1).

Let sᵢ count all simple k-edge paths starting or ending at i, divided by 2dᵏ, with a single-vertex path counted as both. Set σᵢ = +1 on X and −1 on Y. Closing a path at the distinguished edge fixes its rotation. Gained cycles correspond to paths with both ends in X and lost cycles to paths with both ends in Y. Thus Δₖ/dᵏ = ∑σᵢsᵢ. Paths crossing between the sets cancel from this signed endpoint sum.

## Exact short-length comparison

For k = 0, 1 or 2 every walk starting at a fixed vertex is simple. For k = 3 only a triangle returning to the start is excluded. Every vertex lies on t = d(d+1)/2 triangles, by counting arcs from its d out-neighbors to its d in-neighbors. Both endpoint counts are constant and positive at all feasible lengths in these cases, hence the signed sum is negative.

At k = 4 the number starting at i, as well as the number ending there, equals C−cᵢ where C = d⁴−2dt+t and cᵢ is the number of simple four-cycles containing i. Indeed a walk may return to its initial vertex at step three, repeat its first neighbor at step four, or close a four-cycle. The first two events have dt choices each, with t in their intersection. The third event is disjoint from them.

Write O and I for the out- and in-neighbors of i. A four-cycle through i has a unique crossing from O to I among its two internal edges. For a crossing a → b its possible extensions are the predecessors of a in O or the successors of b in I. The number of crossings leaving a is 1 + indegree within O at a, and the number entering b is 1 + outdegree within I at b. Summing gives
$$c_i=\sum_{a\in O} d_O^-(a)(1+d_O^-(a))+\sum_{b\in I}d_I^+(b)(1+d_I^+(b)).$$
Each degree sum has mean (d−1)/2. The corresponding sum of squared degrees is largest for the transitive tournament, since the sum of binomial(degree,2) counts transitive triples. Applying this upper bound and the quadratic lower bound from convexity yields
$$d(d^2-1)/2\ \le c_i\le\ 2d(d^2-1)/3.$$
It follows that Δ₄ = −C + ∑ᵧcᵢ − ∑ₓcᵢ is at most −d(d−1)(5d²−5d−7)/6, strictly negative for d ≥ 2. Here the two sums range over Y and X respectively.

## Uniform estimate

Let P=A/d be the walk matrix of R. Consider a k-step P-walk or its converse walk from i, each with probability one half. Its probability of visiting distinct vertices is sᵢ. For a specified pair of positions at distance t with the earlier position at a, the probability of their equality is the ith entry of
$$S_a\,\mathrm{diag}(P^t),\qquad S_a=(P^a+(P^\mathsf{T})^a)/2.$$
This follows by conditioning on the label at a. The diagonal of a power is the same for the converse.

Put M = k(k+1)/2. A specified repeat has probability at most 1/d since its later step must hit a previously specified vertex. Two distinct repeat constraints have joint probability at most 1/d²: if their later positions differ, impose the required hit at each such step in chronological order. If they share their later position, require the two earlier positions to agree and then require a hit at the shared later position. Thus the mean of s is at least 1−M/d, and the first two Bonferroni inequalities give
$$s=\mathbf 1 - \sum_{t=3}^k W_{k-t}\,\mathrm{diag}(P^t)+e,\qquad
 W_L=\sum_{a=0}^L S_a,\qquad 0\le e_i\le {M\choose2}/d^2.$$
Distances one and two give no repeats. This bound is valid at variable k.

Let Q be orthogonal projection off the constant vector. Since P+Pᵀ=(J−I)/d and P is doubly stochastic, P is normal. On the range of Q all its eigenvalues have the form z = −1/(2d)+iβ. Write a = 1/(2d), τ = 1/d−1/n and ρ² = (d+1)/(2d). Then |z| ≤ ρ. Indeed the nonconstant squared moduli sum to n/d−1 by the Frobenius norm, and the nonreal ones occur in conjugate pairs; a real nonconstant eigenvalue has modulus a ≤ ρ. In an orthonormal eigenbasis the weighted sum of these squared moduli at each individual coordinate is τ, by the corresponding diagonal entry of PPᵀ. All estimates below use d ≥ 2.

On the nonconstant subspace, W_L has eigenvalue ∑_{h=0}^L Re(zʰ). Replacing z by iβ costs at most a∑_{h≥1}hρ^(h−1) = a/(1−ρ)². For iβ the real partial sum lies in [0,1] by the alternating geometric series. Hence the operator norm there is at most 1+a/(1−ρ)², uniformly in L.

At any coordinate, the diagonal of Pᵗ minus 1/n is the spectral average of Re(zᵗ) over the nonconstant eigenvectors using their squared entries as weights. Replacing z by iβ produces an error bounded by t a τ ρ^(t−3) for t ≥ 3. This uses the elementary bound |zᵗ−(iβ)ᵗ| ≤ ta|z|^(t−1) and the local second-moment identity. The replaced values are zero for odd t. For even t they all have the same sign and magnitude at most τρ^(t−2) after summation. A real vector with entries in an interval of width w has centered Euclidean norm at most √n w/2. Consequently
$$\|Q\,\mathrm{diag}(P^t)\|_2\le\sqrt n\,\tau\left(\tfrac12\mathbf{1}_{t\ {\rm even}}\rho^{t-2}+ta\rho^{t-3}\right).$$

Now ∑σᵢ = −1 and the Euclidean norm of σ is √n. Decompose the signed endpoint sum into minus the mean plus the pairing of σ with Qs. Bound the projected repeat terms by the two spectral estimates, and center e using the interval-width bound. Summing the two geometric tails gives the following explicit upper bound on Δₖ/dᵏ:
$$
-1+M/d
+n\tau\left(1+\frac{a}{(1-\rho)^2}\right)
\left(\frac{\rho^2}{2(1-\rho^2)}
+a\left[\frac{3}{1-\rho}+\frac{\rho}{(1-\rho)^2}\right]\right)
+\frac{nM(M-1)}{4d^2}.
$$
The spectral term tends to 1/2. Uniformly for k ≤ n^(1/4), M/d vanishes and the final term is at most 1/4 + o(1). It vanishes as well for k = o(n^(1/4)). This proves the theorem. The argument does not control lengths comparable with n, which enter the all-length total.
