# Regular tournaments through square-root-scale cutoffs

There is an absolute c>0 such that, in every sufficiently large regular n-vertex tournament, for every odd l with 7≤l≤c√n the mean change in l-cycles is strictly negative. The same holds for lengths l−1 and l combined, and for all cycle counts through l combined. The edge supplied by each mean may depend on the length choice. This improves the range of the [trace expansion](regular-length-means.md); the all-length sign is open.

Use its notation m=2k=l−1, degree d=(n−1)/2, skew matrix K and moments M_j. We show that the normalized errors in both moment polynomials there are O(m²/n), uniformly when (m+1)²/d≤1/2. All constants below are absolute. Since the polynomials for the odd length and for the pair are bounded above by −M₁/2, choosing c sufficiently small gives the claim. The shorter exact results cover the initial terms of the cutoff sum.

## Signed error from multiple collisions

On a stationary uniform directed walk of t steps, let Z=K at its ordered endpoints. The signed simple walk sum is n d^t times the expectation of Z multiplied by the indicator of distinct positions. Expand that indicator over permutations of the t+1 positions: a permutation contributes its sign times the indicator that the walk is constant on each cycle. Indeed, on any realized walk the allowed permutations form a product of symmetric groups on positions sharing a vertex; the sign sum is one for a simple walk and zero otherwise. The rank r of a permutation is the number of positions minus the number of cycles, counting fixed points. Rank one gives precisely the single collisions in the trace formula.

For a nonidentity permutation, let a and t−b be its first and last moved positions and E its equality event. Then
$$
|\mathbb E[Z\,1_E]|\le C\rho^{\max(a,b)}d^{-r}
$$
for a fixed ρ<1 and all sufficiently large n. Indeed all but the first time in each nonsingleton cycle must hit a prescribed earlier vertex. The conditional probability of each such hit given the past is at most 1/d. This gives P(E)≤d^(−r). Conditional on the walk from a onward, the free prefix runs backwards from its vertex at a by the reversed transition matrix. Both forward and reversed transitions are normal with norm at most ρ on constants' orthogonal complement: the restriction is (K−I)/(2d) or its transpose, and the squared norm is at most (1+n(n−1)/2)/(n−1)² by singular-value pairing. After one step from a specified vertex the Euclidean distance to uniform is at most 1/√d. After a≥1 steps it is at most ρ^(a−1)/√d. Every column of K has zero sum and Euclidean norm at most √n. Consequently the conditional signed expectation is bounded by Cρ^a. The case a=0 uses |Z|≤1. The same argument for the free suffix uses the zero row sums. E is measurable under each conditioning, so the stronger of these bounds applies.

With a and b fixed, there are at most (2r)²(t+1)^(2r−2) rank-r permutations. To encode them, delete the largest symbol repeatedly from its cycle. For a nonfixed largest symbol record its predecessor and the symbol itself. Reversing the deletions recovers the permutation, inserting after the specified predecessor. There are r recorded pairs; their labels are exactly the moved positions, since each nontrivial cycle of length q contributes q−1 insertions linking all of its members. Specify two slots in this list for the extremal labels, then bound all remaining slots freely. Summing ρ^max(a,b) over nonnegative a,b costs an absolute constant.

For t=m the normalization factor n d^m 2^m/n^m is at most n. Hence all ranks r≥2 together cost at most
$$
 C(n/d)\sum_{r\ge2}r^2\big((m+1)^2/d\big)^{r-1}=O(m^2/n).
$$
For t=m−1 the normalization factor is at most 2, so dropping every rank r≥1 costs O(1/n) by the same series. This step uses the signed cancellation in the unconstrained ends of each walk. Bounding the number of nonsimple walks alone gives a different scale.

## Uniform single-collision and trace estimates

Write B=K/n, Q=I−J/n. For every p≥2,
$$ n|(B^p)_{ii}|\le n\|e_i^TB\|_2\|Be_i\|_2\|B\|^{p-2}\le (1/\sqrt2)^{p-2}. $$
For p=1 the diagonal vanishes. Thus for some fixed θ<1 and large n, the diagonal entries of KA^h after scaling by 2^h/n^h equal n(B^(h+1))ii plus O((h/n)θ^(h−1)) for h≥1. This follows by expanding n B(B−I/n)^h: the omitted terms are bounded by a constant times ((1/√2+1/n)^h−(1/√2)^h). The leading diagonal is O(θ^(h−1)), and it vanishes for even h.

The diagonal of A^r scaled by 2^r/n^(r−1) is (1−1/n)^r plus the diagonal of n(B−I/n)^r Q. For odd r≥3 the latter is O(r/n) by the same binomial estimate and skew symmetry. The identity term with Q costs at most n^(1−r). For even r≥4 the entire scaled diagonal is O(1). These estimates apply for r≤m≤√n.

In the single-collision expression put h=m−r. The normalized summation over vertices is the average of the two scaled diagonal factors multiplied by h+1. For odd r the error replacing them by 1 and the leading h term is O((h+1)(r+h)θ^(h−1)/n). For even r the leading h term vanishes and the same bound suffices. Summing in h gives O(m/n). The trace binomial remainders in the preceding proof already contribute O(m²/n). Together with the permutation estimate this proves the asserted error and range.

The [rank census](regular-collision-ranks.py) directly enumerates permutations and regular walks, checking the sum of all signed rank contributions against the simple walks in three tournaments. Run `python3 regular-collision-ranks.py | diff - regular-collision-ranks.txt`. [Transcript](regular-collision-ranks.txt)

## How many arcs decrease the odd-length count?

For m even with 6≤m≤c√n, the number of arcs decreasing the count at the single length m+1 is at least a constant times
$$
\frac{n^2}{n\rho^m+m^2},
$$
with the absolute ρ<1 from the mixing estimate. In particular a length of order log n with a sufficiently large constant factor has at least order n²/(log n)² decreasing arcs.

To see this, shrink c if necessary so that D_(m+1)≤−n^m/(4·2^m)≤−d^m/4. For distinct fixed vertices u,v the reversal change is the signed difference of the two simple path counts between them. Write P=A/d in this paragraph. After removing the uniform projection, both the first row step out of u and the last column step into v have Euclidean norm at most 1/√d. The intervening m−2 steps have operator norm at most ρ^(m−2) on this subspace. Thus |(P^m)uv−1/n|≤ρ^(m−2)/d, and likewise in reverse.

For walks started at u, the probability of ending at v with a repetition is at most binom(m+1,2)/d². If the later repeated position is before m, the repetition there and the required hit at m each cost at most 1/d. If the later position equals m, the earlier position must hit v and then m must hit it again. An earlier position of zero is impossible in this case because u differs from v. Multiplying by d^m bounds the nonsimple walk count for the fixed endpoints. The absolute individual change is consequently at most a constant times d^m(ρ^m/n+m²/n²). Dividing the magnitude of the negative arc sum by this bound proves the claim.
