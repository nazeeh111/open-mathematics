# Three-message protocols for two quaternionic fixtures

Two exact irreducible triples are perfectly distinguishable with three classical messages. Both protocols start with a projective measurement on a nonquaternionic two-plane and its Kramers complement.

| Input | Obstruction for the same input | Replay |
|---|---|---|
| [Spin fixture](../spin-fixture.py) | Every first measurement supported on quaternionic lines has a uniform error gap in either direction. [Branch obstruction](../spin-branch.md) | `python3 check_spin_glue.py spin` |
| [Imprimitive fixture](../check_imprimitive_graph.py) | No orthogonality-preserving first effect can give the specified pair orthogonal output supports. [Isotropic-graph obstruction](../imprimitive-graph.md) | `python3 check_spin_glue.py imprimitive` |

Run either command in this directory. Omitting the fixture name selects the spin fixture. The verifier uses the standard library and interval arithmetic utilities from the neighboring feedback chart. It loads each canonical rational encoding directly from its obstruction checker, converts the quaternions to complex two-by-two blocks, and independently verifies unitarity, trace orthogonality, and Kramers symmetry.

The [spin seed](spin_glue_rational.json) and [imprimitive seed](imprimitive_glue_rational.json) contain only proposed coordinates and pivots. The checker certifies ten full-rank Bob effects with positive completion weights for each fixture. Its checks of existence, orthogonality, rank, and positivity use exact rational operations and outward interval bounds.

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

The chosen projection and effect coordinates also persist in a relative neighborhood of each fixture among trace-orthogonal triples with this same Kramers symmetry. The projection equations use a nonsingular linear solve with $x$ fixed. Frame independence, the Bob linear solves, and the positive completeness weights are all strict conditions. Their solutions vary continuously, and Kramers conjugation continues to supply the complementary branch. The certificate gives exact points in these neighborhoods and does not assign a numerical radius.
