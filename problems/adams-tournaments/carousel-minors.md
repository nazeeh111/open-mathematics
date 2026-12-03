# Counting cycles from induced minors in a switched transitive tournament

Order the vertices and assign each a sign. For i<j orient i → j when their signs agree, and j → i otherwise. This includes the regular carousel in its parity order. For a nonempty subset U let c(U) be the number of sign changes between successive members of U in the induced linear order. Then
$$
 (-1)^{|U|+1}\det A_U=\lfloor c(U)/2\rfloor.
$$
Here A is the zero-one adjacency matrix. In particular the right side can be used to count *all lengths* by a positive sum over disjoint subsets.

**Minor proof.** Two successive vertices of equal sign have identical relations to every outside vertex. So do the first and last if their signs differ. Whenever u → v are such twins, order u just before v by simultaneously permuting rows and columns. Subtract row v from row u. The new row u has a single 1 in column v. Expanding there gives minus the determinant after deleting u: the surviving column u represents v because their entries away from the pair agree, and its entry in row v is zero. Thus removing the duplicate preserves the signed minor on the left.

Remove duplicates within each equal-sign run. This leaves an alternating word of length 1+c(U). If its length is even, the opposite-sign first and last vertices are twins; removing the last leaves an odd alternating word. The final length is 2d+1 with d=floor(c(U)/2). For d=0 its adjacency determinant is zero. Otherwise its tournament is the regular carousel (label t corresponds to the residue obtained by multiplying t by the inverse of two modulo 2d+1). Its adjacency eigenvalues are sums of powers 1 through d of the corresponding roots of unity, with value d at 1. The product at the remaining roots is one: write the sum as ξ(1−ξᵈ)/(1−ξ), use gcd(d,2d+1)=1 and multiply. Thus the final signed minor equals d.

**Cycle and reversal formulas.** For any tournament G set w(U)=(−1)^(|U|+1) det A_U for nonempty U. The determinant det(I−A diag(x)) is 1 minus the sum of w(U) times the square-free monomial on U. The negative formal logarithm also equals the sum over positive powers of the trace of (A diag(x)) raised to that power divided by the power. For a square-free monomial, only simple directed cycles occur in the trace, and division counts each rotation class once. Expanding the scalar logarithm therefore gives the total cycle count as a sum over unordered collections of b≥1 disjoint nonempty subsets, each weighted by (b−1)! times the product of their w values. Vertices outside the collection are allowed. For the signed-order model the minor proof makes all these products nonnegative.

When one edge e is reversed, only sets U containing both endpoints have changed w. A disjoint collection can use at most one such U. Consequently its total difference, summed over all collections, is
$$
 \sum_{U\supseteq e} (w_{G^e}(U)-w_G(U)) F(V\setminus U),
$$
where F(W) sums the products of w over *ordered* collections of disjoint nonempty subsets of W, including the empty collection. The ordering supplies exactly the factorial from the logarithm. In fact F(W) is the permanent of I+A restricted to W for any loopless digraph. In the ring with each variable squared equal to zero, the reciprocal determinant is the exponential of the simple-cycle sum just derived. Its square-free terms count collections of vertex-disjoint directed cycles, the factorial in the exponential canceling their orderings. Summing over all supports in W gives the permanent by filling the unused vertices with fixed points. In particular F(W) is always at least one. A two-edge shortcut can give a positive summand even when the total is negative. This formula does not settle the sign in general.

The [exact control](carousel_minors.py) compares the run formula with integer determinants and the resulting reversal formula with direct cycle recounts.

## Explicit flip coefficient inside one subset

Compress equal-sign runs in U as above, merging the last run followed by the first when their signs differ. This gives transitive chains over a carousel of order q=2d+1. For d≥1 let P be the cyclic forward shift on the quotient residues, in adjacency-matrix convention. Its adjacency matrix B equals P+⋯+Pᵈ and
$$B^{-1}=-I-P^d+J/d.$$
Indeed B(I+Pᵈ)=P+⋯+P²ᵈ=J−I and BJ=dJ.

The inverse M of the *expanded* adjacency matrix on U has an equally short description. To solve Ax=y, the coordinate of a nonfirst chain vertex is the preceding y entry minus its own y entry. At the first vertex of chain i the solution is minus its own y entry, minus the last y entry of chain i+d, plus 1/d times the sum of the last y entries of all chains. To see this, differences of successive rows recover all nonfirst coordinates. The last row of each chain gives B applied to the vector of chain sums of x. Apply the displayed inverse and subtract the already recovered nonfirst coordinates.

For an arc u → v within U, the rank-two determinant lemma now gives
$$w_{G^e}(U)-w_G(U)=d\left(M_{uv}-M_{vu}+M_{uu}M_{vv}-M_{uv}M_{vu}\right).$$
The update adds the matrix unit at (v,u) and subtracts the unit at (u,v). If d=0 the induced tournament is transitive instead. Its change in w is one exactly when U has at least three vertices and the flipped edge connects the first vertex of its transitive order to the last. Indeed any new cycle cover must be one spanning cycle through the sole backward edge. Otherwise the change is zero.

For example in the full regular carousel of order 2d+1, the coefficient change on the full vertex set is d−2 for steps smaller than d and −1 for step d. Subset contributions of different signs can thus be necessary. The [inverse check](carousel_inverse.py) compares the formulas with directly flipped determinants.
