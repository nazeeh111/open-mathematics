# Mean descent over a growing range of lengths in regular tournaments

Let D_l be the sum, over the arcs of a regular n-vertex tournament, of the change in the number of simple directed l-cycles when that arc alone is reversed. For every fixed k≥3, both D_(2k+1) and D_(2k)+D_(2k+1) are strictly negative for all sufficiently large n, uniformly over the tournament. In fact this holds simultaneously for 6≤2k≤L(n) whenever L(n)=o(n^(1/4)). By the [exact short-length results](regular-sign.md), some arc therefore decreases the count through any odd cutoff in this range. These are means over arcs for each length or cutoff; the decreasing arc may depend on the cutoff. Lengths up to n enter the original conjecture.

## Trace and collision expansion

Let A be the adjacency matrix, K=A−Aᵀ, d=(n−1)/2, P=J/n and Q=I−P. Regularity gives KP=PK=0 and
$$ A^h=d^hP+2^{-h}(K-I)^h Q. $$
For m≥2 the simple path v₀,…,vₘ contributes K[v₀,vₘ] to D_(m+1). Cutting a cycle at the reversed edge gives this sign and counts it once. Allowing walks instead gives −tr(KA^m). Walks with equal endpoints have zero weight.

Write m=2k. For the even cycle length m we need only the leading term: a repeated position in its m-vertex walk leaves at most m−1 free labels. For length m+1 keep all single repetitions. Two distinct equalities among positions leave at most m−1 free labels, even when they share a position. Truncating inclusion-exclusion after single equalities makes an absolute error at most the sum of pairwise intersection counts: for a walk with b equalities the discrepancy is at most binom(b,2). Each walk has weight of absolute value at most one. An equality at distance r=1 or 2 is impossible, and r=m forces zero weight. For 3≤r<m and a fixed pair of positions the excised closed subwalk contributes (A^r)ii at its repeated vertex i. The remaining closed walk, with one distinguished K edge, contributes −(K A^(m−r))ii there: the actual two factors on either side of K are powers of A, which commutes with K. Subtracting these repeated walks gives
$$
D_{m+1}=-\operatorname{tr}(KA^m)+
\sum_{r=3}^{m-1}(m+1-r)\sum_i (A^r)_{ii}(KA^{m-r})_{ii}
+O(m^4 n^{m-1}).
$$

Let x_i be the squared singular values of K divided by n², and M_j their jth power sum. Then M₁=1−1/n. Nonzero singular values of the real skew matrix occur in equal pairs, so every x_i≤1/2. Also tr(K^(2j))=(−1)^j n^(2j) M_j. Expanding on Q yields the following two formulas with absolute errors O(m⁴/n) in the displayed normalization:
$$
\frac{2^mD_{m+1}}{n^m}=
\sum_{j=1}^{k}2j(-1)^j M_j+O(m^4/n),
\qquad
\frac{2^mD_m}{n^m}=-2(-1)^k M_k+O(m^4/n).
$$

For detail, in −tr(KA^m) the top odd power of K has zero trace. The next term is m tr(K^m)/2^m. For length m the corresponding leading term is −tr(K^m)/2^(m−1). In the collision term write h=m−r. If r is even, the diagonal of the leading odd power K^(h+1) vanishes. If r is odd, the diagonal of K^r vanishes and (A^r)ii=n^(r−1)/2^r+O(2^r r n^(r−2)). Thus the leading contribution of this distance is (h+1)n^(r−1)tr(K^(h+1))/2^m. Substituting h+1=2j gives the terms j=1,…,k−1 with their stated signs.

For the sharper uniform errors, sample a directed walk by choosing its first vertex uniformly and each step uniformly among its d successors. Each prescribed equality to an earlier vertex has conditional probability at most 1/d at its later time. Two distinct equalities cost at most 1/d²: if they have the same later index, rewrite them by equating the two earlier positions and then imposing one equality at the later index. There are n d^m equally likely walks. Thus the length-(m+1) intersection error above is at most O(m⁴ n d^(m−2)); the omitted single equalities for length m cost O(m² n d^(m−2)). After normalization these are O(m⁴/n).

For completeness assume m≤√n. For p≥1, |(K^p)ii|≤n^(p−1) by counting intermediate labels, and |tr(K^p)|≤n^p. The binomial tail starting at index b in a power h≤m obeys
$$
\sum_{l=b}^h {h\choose l} n^{-l} \le (h/n)^b e^{h/n}.
$$
Thus the discarded terms in the trace expansions, using b=2 or b=1 respectively, are O(m² n^(m−1)/2^m) before normalization. Likewise (KA^h)ii differs from (K^(h+1))ii/2^h by O(h n^(h−1)/2^h). For odd r≥3, expand the displayed formula for A^r. Its skew leading power has zero diagonal, the constant-eigenvector part differs from n^(r−1)/2^r by at most r n^(r−2)/2^r, and the remaining binomial terms cost O(r n^(r−2)/2^r). Here the final identity-matrix term has diagonal at most one before division by 2^r, and subtracting P from the constant binomial term only decreases that bound. For even r the same expansion retaining the leading skew power gives |(A^r)ii|=O(n^(r−1)/2^r). Consequently the product error per vertex and distance is O(m n^(m−2)/2^m), including even r. Summing distances with multiplicities and vertices gives O(m³/n) after normalization. All implied constants are absolute.

## Sign

For 0≤x≤1/2 the polynomial for the odd length starts −2x+4x²−6x³. For the paired lengths only the last coefficient changes, from 2k to 2k−2 in absolute value. For k=3 either polynomial is at most −2x+4x²−4x³. For k≥4, the third and fourth terms together are at most −2x³. Every later pair starting at a negative term is nonpositive since (j+1)x≤j, and shortening the final negative term still leaves it nonpositive. Hence both polynomials are at most −2x(1−x)²≤−x/2 for all k≥3. Summing over i gives at most −(1−1/n)/2 before the error. The error tends to zero uniformly for m≤L(n)=o(n^(1/4)). Adding the negative pair sums starting at length four, and the strictly negative triangle sum, proves the cutoff statement.

The [control](regular-length-means.py) enumerates walks in three regular tournaments and compares the signed count at each repetition distance with its matrix expression. Run `python3 regular-length-means.py | diff - regular-length-means.txt`. [Transcript](regular-length-means.txt)

An [endpoint mixing estimate](regular-birthday.md) improves the cutoff to c√n for an absolute positive c.
