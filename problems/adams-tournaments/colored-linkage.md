# A signed path-cover inequality in every colored tournament

Color the vertices of a finite tournament with k nonempty colors. For a permutation π of the colors count ordered k-tuples of vertex-disjoint nonempty directed paths, where path i starts in color i and ends in color π(i). Singletons are allowed. Fix the union S of the paths in advance. **The sum of the even-permutation counts strictly exceeds the sum of the odd-permutation counts whenever S meets every color.** If S misses a color, both sums vanish. The result holds separately for every S.

In particular, in every two-colored tournament there are strictly more disjoint pairs preserving both endpoint colors than exchanging them, on every support meeting both colors. This proves the [mixed-triple reversal comparison](triangle-chain.md#exact-remaining-comparison) for every binary-labeled exterior, including arbitrary strongly connected components containing both labels. There is no restriction on the orientations within or between the exterior color classes. The selected chain reversal strictly reduces the total for both residual masks. If one color is absent the negative internal change still gives strictness. With arbitrary four-type exterior attachments the mixed-triple problem remains open.

Since the full-support excess is a positive integer, summing over supports gives an excess of at least the product of (2 to the color-class size minus one) over all colors. This lower bound on the path excess is sharp for every list of positive class sizes: order the colors as contiguous blocks in a transitive tournament. A path can only move weakly forward in block order, so the endpoint permutation must be the identity. On each eligible support there is exactly one cover, the increasing path in each color.

For exterior class sizes a,b this bounds the decrease at the selected chain arc below by 1+4(2^a−1)(2^b−1), even before adding the nonnegative single-path terms in the mixed-triple formula.

## Proof

Let A be the zero-one adjacency matrix, U the vertex by color matrix with a single one in each row, and X the diagonal matrix of commuting vertex variables. Work over real formal power series. Set
$$
F=U^T(I-XA)^{-1}XU.
$$
Entry ij counts all directed walks from color i to color j by their visited vertex multiset, with the singleton walks supplied by X. In det F the square-free coefficient on S counts exactly the signed disjoint path tuples above: repeated vertices in any walk or across walks give an exponent at least two. The starting colors specify the tuple order uniquely.

By the Schur complement,
$$
\det F=\frac{\det\begin{pmatrix} I-XA & XU \\ -U^T &0 \end{pmatrix}}{\det(I-XA)}.
$$
The numerator is multiaffine by row linearity. Its coefficient on S is the determinant of the real block matrix
$$
\begin{pmatrix} -A_S & U_S \\ -U_S^T & 0 \end{pmatrix},
$$
where U_S keeps the rows in S and all k columns. Indeed choosing the constant term in every upper row outside S fixes the matching diagonal column, with positive cofactor sign. If S misses a color the matrix has a zero column. Otherwise U_S has rank k. Use an orthonormal basis in the upper coordinates whose first k columns span the range of U_S, and let Q consist of the remaining columns. In this basis U_S has the form (R,0) in vertical blocks with R invertible. Simultaneously changing row and column basis preserves the determinant. Expanding in the last k rows and columns gives
$$
(\det R)^2\det\big(Q^T(-A_S)Q\big).
$$
For the sign, the forced top-to-bottom and bottom-to-top blocks exchange two k-dimensional coordinate groups, contributing (−1)^k, which cancels the sign of det(−Rᵀ).

The all-ones vector on S is the sum of the columns of U_S. Thus Q is orthogonal to it. The tournament identity A_S+A_Sᵀ=J−I now shows that the compression has symmetric part I/2. Its determinant is positive: it is I/2 plus a real skew-symmetric matrix, whose nonreal eigenvalues occur in conjugate pairs and whose real eigenvalues are zero. In dimension zero the determinant is one. Hence the numerator coefficient on every full-color support is positive.

Finally the reciprocal denominator equals
$$
\exp\left(\sum_{r\ge1}\mathrm{tr}((XA)^r)/r\right).
$$
This formal identity follows by differentiating the log determinant after replacing X by tX, then integrating in t from zero. Each trace has nonnegative coefficients, and the exponential has constant term one. Multiplication therefore preserves strict positivity on every full-color square-free support. This proves the inequality.

The [direct enumerator](colored-linkage.py) lists vertex permutations and cuts them into nonempty paths in starting-color order. It counts signs by endpoint inversions without using a determinant. Every labeled tournament through five vertices is checked for each color-size partition; relabeling vertices and colors covers all assignments. Smaller supports are included by taking the induced tournament. Run `python3 colored-linkage.py | diff - colored-linkage.txt`. [Transcript](colored-linkage.txt)
