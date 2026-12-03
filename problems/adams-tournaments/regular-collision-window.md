# Regular tournaments beyond the square-root cutoff

In every sufficiently large regular n-vertex tournament the mean reversal change is strictly negative at **each individual length t+1**, of either parity, whenever
$$ C_0\log n\le t\le \tfrac1{10}\sqrt{n\log n}. $$
Here log is natural and C₀ is an absolute constant. Together with the [shorter-length result](regular-birthday.md) this gives a decreasing edge for the count through every odd cutoff up to the displayed upper limit, and through every cutoff in the displayed window (rounding to integer lengths). Individual edges may depend on the cutoff. The region near Hamilton cycles remains uncontrolled.

## Endpoint formula

Let A be the adjacency matrix, d=(n−1)/2, P=A/d, K=A−Aᵀ and x_i the squared singular values of K divided by n². For a stationary P-walk from time 0 to t write Z=K at its ordered endpoints. The arc sum D_(t+1) is n d^t times the expectation of Z on simple walks, with zero contribution from the other walks. We prove, uniformly in the window,
$$
D_{t+1}/d^t=
-e^{-t^2/(2n)}\,2(1-1/n)^2\sum_i\frac{x_i}{(1+x_i)^2}
+o(e^{-t^2/(2n)}).
$$
Since Σx_i=1−1/n and each x_i≤1/2, the spectral factor stays bounded away from zero.

Use the permutation expansion and the endpoint estimate in the [square-root proof](regular-birthday.md#signed-error-from-multiple-collisions). Rank r terms have sign (−1)^r. If the first and last moved times are a and t−b, each expectation is bounded by Cρ^max(a,b)/d^r for an absolute ρ<1. The identity permutation contributes O(nρ^t) after the normalization n times expectation: use endpoint mixing and the zero row sums of K.

First assume t≥n^(1/4). We record quantitative truncations since the main term can tend to zero. Write R=ceil(log n), T=t+1, and λ=T²/d≤0.03 log n for large n. A rank-r permutation is encoded by r distinct transpositions with increasing larger endpoints. For fixed extremal times there are at most (2r)² T^(2r−2)/r! codes. Indeed all r! reorderings of each code are distinct, and sorting by larger endpoint recovers the code. Fix a slot containing each extremum and bound all other slots freely. After summing endpoint damping, the absolute normalized contribution of ranks above R is bounded by a constant times the tail of Σ r² λ^(r−1)/r!. It is O(n^(−2)) using r!≥(r/e)^r and the ratio bound for successive terms. This remains valid if λ<1, by bounding λ above by 0.03 log n before estimating this tail.

Take B=ceil(H log n) with absolute H large enough that ρ^(B−2)≤n^(−12). Terms with a or b above B cost O(n^(−9)) by the same factorial sum and geometric endpoint damping. Restrict now to r≤R, a,b≤B. Call a code bad if two of its 2r slots repeat a time, or if two distinct occupied times differ by at most B. For r≥2 the number of bad codes at fixed extrema is at most
$$ (2r)^4(2B+1) T^{2r-3}/r!. $$
Choose slots for the extrema and for a close pair. The two extremal slots cannot themselves form the close pair since t−2B>B. At least one additional slot then has at most 2B+1 possibilities given the other. For rank one the two occupied times already have large separation. Thus all bad contributions cost at most a polynomial in log n times exp(λ)/t, after summing the at most (B+1)² extremal choices and applying the bound d^(−r). This error is O(n^(−0.20)) for sufficiently large n, since t≥n^(1/4).

## Separated pairs

In the remaining codes the r transpositions are disjoint and all gaps between touched times exceed B. The stationary joint law at those 2r times equals the independent uniform law up to a pointwise relative error O(r n^(−11)). In fact |n(P^g)uv−1|≤(n/d)ρ^(g−2) by smoothing once at each end. Multiply the transition probabilities over the consecutive gaps. Conditional on the touched states, the endpoints are obtained by the free reversed prefix and free forward suffix, independently. Their conditional expectation of Z has absolute value at most one. Under independent uniform touched states the equality event has probability n^(−r). Hence the replacement error summed over codes, including the normalization n, is negligible, O(n^(−8)), by the same factorial bound.

With independent uniform touched states a matching gives zero unless the first and last touched times are partners: otherwise their states remain independent and uniform under the equality constraints, and Z averages to zero. If they are partners, the conditional mean is
$$ T_{a+b}=\operatorname{tr}\big(K(P^T)^{a+b}\big)/n. $$
Indeed the two free endpoints propagate backwards and forwards from the same uniform vertex. Distinct interior pairs impose no other constraint on those endpoints. Restore also the close-gap matchings in this independent calculation, using the bad-code bound just proved and n^(−r)≤d^(−r).

Once the extreme pair is fixed, there are exactly binom(t−a−b−1,2r−2) times (2r−3)!! matchings, with the empty interior giving one at r=1. Uniformly for our retained parameters this is
$$
\frac{t^{2r-2}}{2^{r-1}(r-1)!}\left(1+O(r(B+r)/t)\right).
$$
This follows by multiplying the 2r−2 successive factors of the falling factorial. After multiplying by n^(1−r) and summing, the absolute approximation error is bounded by a polynomial in log n times exp(λ)/t. Extending the resulting exponential series past R uses the previous factorial tail bound. Since the rank-one sign is negative, the signed series sums to −exp(−t²/(2n)). We may now extend the endpoint sum over a,b to infinity: |T_h|≤Cρ^h by endpoint mixing (or the spectral formula), so its tail is negligible. The errors above are all little-o of exp(−t²/(2n)), which is at least n^(−1/200) in this window.

On constants' orthogonal complement the sum of the endpoint matrices is the square of the convergent geometric resolvent for Pᵀ. If K has eigenvalue iμ there, Pᵀ has eigenvalue (−1−iμ)/(n−1). Thus the contribution to Σ_(a,b) T_(a+b) is the real part of iμ(n−1)²/[n(n+iμ)²]. This is exactly 2(1−1/n)² x/(1+x)² for x=μ²/n². The constant eigenvector contributes zero. This proves the formula and the sign.

## Lower end of the window

For C₀ log n≤t≤n^(1/4), the rank-at-least-two bound from the square-root proof is O(t²/n)=o(1), in the normalization n times expectation and for either parity. Choose C₀ large enough that nρ^t=o(1). Only the rank-one sum remains. For a,b≤t/4 the extreme touched times have gap at least t/2. Replacing their joint law by the uniform product costs O(ρ^(t/2−2)) in each normalized rank-one term, by the same multiplicative transition bound. There are at most (t+1)² terms. The remaining terms have total O((t+1)²ρ^(t/4)) by endpoint damping, including the tail when extending the limiting endpoint sum to infinity (sum the geometric series in max(a,b)). Thus the normalized sum equals minus the spectral factor plus o(1), uniformly in this lower range. Since t²/n=o(1), this also yields the displayed exponential formula there.

The [independent-state control](regular-collision-window.py) enumerates partner assignments and free endpoint walks in two regular tournaments. It checks the conditional trace term and the vanishing of nonpartner cases exactly with rational arithmetic. Run `python3 regular-collision-window.py | diff - regular-collision-window.txt`. [Transcript](regular-collision-window.txt)
