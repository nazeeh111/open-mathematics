# Isolating two receiver supports while retaining a third overlap condition

Let $I,W,V$ be the unitary encodings of any orthogonal ququart triple. There is a rank-two projection $P$ such that $WPW^*=I-P$ and
$$
 \operatorname{tr}(PV)=\operatorname{tr}((I-P)V)=0 .
$$
Thus, after Alice measures $P^T,(I-P)^T$, the receiver supports of the first two labels are disjoint, and the first and third conditional states are orthogonal. A further complex equation decides whether the second and third conditional states are orthogonal too. It can fail for every choice of such a projection on the [rational example](pair-isolation/).

Choose an eigenbasis in which $W=\operatorname{diag}(\lambda,-\lambda,\mu,-\mu)$. The antipodal spectral pairing follows from the [even characteristic polynomial](binary-label.md), and repeated eigenvalues are allowed. Write the diagonal of $V$ as $(u,v,r,s)$. Its two trace equations give
$$
 u+v=-(r+s),\qquad \bar\lambda(u-v)=-\bar\mu(r-s).
$$
Taking squared moduli and adding yields $|u|^2+|v|^2=|r|^2+|s|^2$. The two diagonal $2\times2$ blocks of $V$ have the same squared Frobenius norm: subtract the squared norm of the upper-right cross block from the norm sum in the top block row and in the right block column, each equal to two. Subtracting the equal diagonal contributions leaves
$$
 |V_{12}|^2+|V_{21}|^2=|V_{34}|^2+|V_{43}|^2 .
$$

For phases $x,y$, take the plane spanned by $(1,x,0,0)^T/\sqrt2$ and $(0,0,1,y)^T/\sqrt2$. The image under $W$ is the complementary plane. Since $V$ is traceless, $2\operatorname{tr}(PV)=L(x)+M(y)$, where
$$
 L(x)=V_{12}x+V_{21}\bar x,\qquad M(y)=V_{34}y+V_{43}\bar y .
$$
As real linear maps of the complex plane, $L,M$ have equal squared Frobenius norms by the preceding identity. If both are singular, choose unit null vectors. Otherwise interchange the pairs if necessary so $M$ is invertible. For $T=-M^{-1}L$, the equality $\operatorname{tr}(MTT^T M^T)=\operatorname{tr}(MM^T)$ prevents both singular values of $T$ from being strictly below one or both from being strictly above one. There is a unit $x$ with $|Tx|=1$, by continuity between singular directions. Taking $y=Tx$ proves the assertion on both branches.

For a full protocol through these planes the extra requirement is $\operatorname{tr}(P W^*V)=0$. Form real matrices for the real and imaginary parts of $L(x)+M(y)$ and for the same expression with $V$ replaced by $W^*V$. Stacking the four rows gives a $4\times4$ real matrix acting on $(\Re x,\Im x,\Re y,\Im y)$. A successful projection of the displayed form exists exactly when its kernel contains a nonzero vector with equal squared norms in the two coordinate pairs. This last condition is a quadratic form on the kernel, so it can be tested by its minimum and maximum eigenvalues, including a zero eigenvalue. When $\lambda/\mu$ is nonreal, these graph planes exhaust the rank-two projections carrying the first two labels into disjoint supports, by the isotropic-plane argument in the [certificate](pair-isolation/).

If all four equations hold, Bob first tests the two supports. Each outcome rules out one of the first two labels and preserves the other pair’s orthogonality, since the surviving member of the first two labels is supported wholly on that outcome. Two orthogonal pure states can be distinguished with Bob measuring first and Alice reading the label. Bob combines his two local operations and sends a single reply. If only the first two equations hold, the unspecified overlap can survive even after retaining the whole postmeasurement quantum system. The partial reduction then gives no exact three-label protocol.
