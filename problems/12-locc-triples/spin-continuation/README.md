# A three-message protocol for the quaternionic fixture

The exact irreducible triple from [the quaternionic branch obstruction](../spin-branch.md) is perfectly distinguishable with three classical messages. The first measurement is projective on a nonquaternionic two-plane. Its complement is the image of that plane under the Kramers antiunitary. The [obstruction proof](../spin-branch.md) rules out any first measurement with all effects supported on quaternionic lines, in either initiating direction, even with arbitrary separable continuation. The protocol moves outside that class.

Run `python3 check_spin_glue.py` from this directory. The verifier uses the standard library, interval arithmetic utilities from the neighboring feedback chart, and the [rational seed](spin_glue_rational.json). It loads the canonical rational quaternion blocks directly from [the obstruction fixture](../spin-fixture.py), converts them to complex two-by-two blocks, and independently verifies unitarity, trace orthogonality, and Kramers symmetry. It certifies ten full-rank Bob effects with positive completion weights. The seed contains only proposed coordinates and pivots. The checker decides existence, orthogonality, ranks, and positivity by exact rational operations and outward interval bounds.

## Transcript

1. Alice makes the complementary rank-two projective measurement in transposed sender coordinates and sends the outcome to Bob.
2. Bob applies the branch's ten-effect POVM using positive square roots and sends the outcome to Alice.
3. Alice measures the indicated orthonormal basis of her two-plane and sends the basis outcome. Bob now has three mutually orthogonal conditional vectors and reads the label.

The `+` Alice branch is certified directly. Simultaneous Kramers conjugation carries the projector to its complement, the Bob effects to effects with the same positivity and completeness, and the terminal basis to an orthonormal basis with the same zero overlaps. Conjugating a POVM by the antiunitary here specifies its classical matrix description. The participants implement the resulting POVMs and do not apply a physical antiunitary channel.

## Certificate

Write $\Gamma(x)=\sum_a x_a\Gamma_a$, where the five Clifford matrices are those in the [branch obstruction](../spin-branch.md). Take the seed's rational vector $x$ and solve four rational linear equations for $y$: $x^T y=0$ and
$$
\operatorname{tr}\bigl(i\Gamma(x)\Gamma(y)U_i^*U_j\bigr)=0
\qquad(i<j).
$$
The three traces are purely imaginary because $i\Gamma(x)\Gamma(y)$ is odd under Kramers conjugation and all relative gates are even. Normalize by setting
$$
J=\frac{i\Gamma(x)\Gamma(y)}{\|x\|\,\|y\|},\qquad P=\frac{I+J}{2}.
$$
The Clifford relations and $x^Ty=0$ make $J$ a traceless Hermitian involution. Its odd parity makes the two projectors complementary under Kramers conjugation. The trace conditions and Hilbert–Schmidt orthogonality make both Alice outcomes preserve orthogonality. A rational square-root enclosure bounds the normalization.

Choose two independent columns of $P$ as a frame $A$ and put $G=A^*A$. For a terminal basis, take $h=(1,z)^T$ with the seed's complex rational $z$, and take $h'=(-\overline{(Gh)_2},\overline{(Gh)_1})^T$. Then $Ah,Ah'$ are nonzero and orthogonal. Alice measures their normalized complex conjugates in the physical sender coordinates. For Bob's candidate positive effect $B$, test the equations
$$
(U_i A h)^*B(U_j A h)=0,\qquad
(U_i A h')^*B(U_j A h')=0
\qquad(i<j).
$$
These twelve real equations and trace normalization fix thirteen real coordinates of $B$ once the other three are taken from the rational seed. The checker certifies the linear solves and $B\succ0$ for all ten candidates. Rank six of the orthogonality constraints on the whole Alice branch, together with ten independent candidate columns, shows that the candidates span the branch's ten-dimensional space of orthogonality-preserving effects. A ten-coordinate solve certifies strictly positive weights giving $I/4$. Since the identity already lies in that space, the remaining coordinates follow. Multiplying the weights by four produces Bob's POVM.
