# Certified first projection

The encodings are the exact chart triple defined in the parent `instance.py`.
The rational data in `projection_seed.json` specify a unique root of six real
polynomial equations, with two of the eight real graph coordinates held fixed.
They define a rank-two projection preserving every pairwise orthogonality.

Permute rows into the order `(2,3,0,1)` and put

\[
A_0=\begin{pmatrix}I_2\\Z\end{pmatrix},\qquad
A_1=\begin{pmatrix}-Z^*\\I_2\end{pmatrix},\qquad
G=A_0^*A_0=I_2+Z^*Z.
\]

Restore the original row order on both frames. The eight coordinates are the
four row-major real entries of \(Z\), followed by its four imaginary entries.
Both frames are injective and \(A_0^*A_1=0\), so their ranges are complementary
orthogonal planes. Their orthogonal projections are
\(P_b=A_b(A_b^*A_b)^{-1}A_b^*\), with \(P_1=I-P_0\).

For each pair \(i<j\), impose

\[
\operatorname{tr}\left(\operatorname{adj}(G)
 A_0^*U_i^*U_j A_0\right)=0.
\]

These are six real polynomial equations. Since \(G\) is positive definite,
its determinant is nonzero and dividing these equations by \(\det G\)
gives \(\operatorname{tr}(P_0U_i^*U_j)=0\). Tracelessness of the original
relative unitaries gives the same statement for \(P_1\). Thus Alice's physical
measurement \(P_0^T,P_1^T\) preserves orthogonality, and each outcome has
probability one half under every label.

Run `python3 check_projection.py`. The checker encloses the exact algebraic
encodings by rational intervals, fixes coordinates 0 and 6, and varies the
other six in radius \(10^{-8}\) boxes around the rational centers. It evaluates
the six equations and their analytic Jacobian on those boxes. A rational
preconditioner proposed by Decimal arithmetic is accepted only after rational
interval checks bound \(\|I-TF'\|_\infty<4.08\cdot10^{-6}\) and
\(\|TF(x_0)\|_\infty<1.43\cdot10^{-14}\). The latter plus the former times
the box radius is strictly below the radius. Banach's theorem gives the unique
root in that box. The same norm bound makes the square preconditioner
invertible, so its fixed point solves the original equations. Exactness uses
the root, not the rounded seed. This certifies only the first measurement;
continuation needs separate certificates.

For downstream verification the checker returns the tighter root enclosure
with radius \(\|TF(x_0)\|_\infty/(1-q)\), rounded upwards to a multiple
of \(10^{-14}\). This follows by applying the contraction inequality
between the fixed point and the center. The two held coordinates remain exact.

The refined rational centers preserve the two held coordinates. With the exact
input enclosure the returned active-coordinate radius is \(2\cdot10^{-14}\).
The optional `gates` argument uses a caller-supplied interval enclosure
consistently in every equation and derivative; a passing check is then uniform
for all exact encoding triples in that enclosure. Orthogonality and unitarity
remain hypotheses of the interpretation as complementary preserving projections.
