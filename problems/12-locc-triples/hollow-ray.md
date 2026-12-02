# One hollow ray gives an entire one-way protocol

**Theorem.** Let $U_0,U_1,U_2$ encode three mutually orthogonal maximally entangled pure states on $\mathbb C^4\otimes\mathbb C^4$. For Alice-to-Bob discrimination the following are equivalent:

1. Some unit vector $x$ satisfies $\langle U_i x,U_j x\rangle=0$ for all $i\ne j$.
2. There is an orthonormal basis consisting of such vectors.
3. A one-way LOCC protocol distinguishes the triple perfectly.

Moreover, **every** vector in item 1 can be included in a basis in item 2. The protocol uses one copy, one classical message and no shared ancilla. For the other communication direction use the transposed encodings.

The implication from a basis to a protocol is immediate: Alice measures the conjugate basis and tells Bob the outcome, after which his three candidate vectors are orthogonal. Conversely, on every nonzero first effect of any successful one-way protocol Bob's three conditional supports must be orthogonal. Refine that effect into rank-one terms. Each term's three conditional vectors lie in their respective original supports and are nonzero because every input has a full-rank Alice marginal. Any such term gives a vector in item 1, using transposed coordinates. General measurable outcomes give the same conclusion by taking positive densities with respect to the scalar trace measure. This is the usual one-way POVM criterion. The extension from one vector to a basis is proved below. [Nathanson, Proposition 1](https://arxiv.org/pdf/1310.4220)

## Compressing the three conditions to dimension three

Multiply on the left by $U_0^*$ and write the triple as $I,W,V$. In a common orthonormal basis with $e_0=x$, $e_1=Wx$, $e_2=Vx$, the remaining coordinate $e_3$ is any unit complement. Identify the four coordinate labels with the real quaternion basis $1,\mathbf i,\mathbf j,\mathbf k$, and extend all real matrices complex linearly. Let $L_1,L_2,L_3$ be the real orthogonal matrices for left multiplication by the respective imaginary units. Since $L_1e_0=e_1$ and $L_2e_0=e_2$, there are qutrit unitaries $A,B$ such that
$$
 W=L_1(1\oplus A),\qquad V=L_2(1\oplus B).
$$
Let $J_a$ be the lower-right three-by-three block of $L_a$. It is the real skew-symmetric matrix for cross product with the $a$th coordinate vector. Since $L_1^T L_2=-L_3$, the compressions of $W,V,W^*V$ to $e_0^\perp$ are
$$
 J_1 A,\qquad J_2 B,\qquad -A^*J_3 B .
$$
They all have trace zero: the original relative unitaries are traceless and $e_0$ is hollow for every pair. We will find three orthonormal vectors in this complement on which all three quadratic forms vanish.

## Symmetrizing the first two qutrit blocks

The condition $\operatorname{tr}(J_1 A)=0$ says $A_{23}=A_{32}$ in qutrit coordinates $1,2,3$. Write
$$
 A=\begin{pmatrix}a&b&c\\d&e&f\\g&f&h\end{pmatrix}.
$$
For a unitary, the cofactor matrix is $(\det A)\bar A$. Its $23$ and $32$ entries agree, yielding $bg=cd$. Comparing norms of the second row and second column gives $|b|=|d|$, and comparing the third row and third column gives $|c|=|g|$. Thus $(b,c)=\eta(d,g)$ for a phase $\eta$, also when one coordinate vanishes; if both do, choose any phase. It follows that $A=D_1 S$, where $D_1=\operatorname{diag}(\eta,1,1)$ and $S$ is a symmetric unitary. Applying the same argument with the second coordinate as distinguished axis gives $B=D_2 T$ with $D_2=\operatorname{diag}(1,\xi,1)$ and $T$ symmetric unitary.

There is an orthonormal basis $y_j$ on which $S y_j=\bar y_j$ and $T y_j=\lambda_j\bar y_j$ with $|\lambda_j|=1$. Indeed $y\mapsto\overline{S y}$ is an antiunitary involution. Its fixed real space has an orthonormal real basis spanning the complex space: decompose any vector into a fixed part and $i$ times a fixed part, then use real Gram–Schmidt. For the unitary $Q$ with these basis columns we have $Q^T S Q=I$. The unitary $Q^T T Q$ is symmetric, and its real and imaginary parts are commuting real symmetric matrices by unitarity. A real orthogonal change of this basis diagonalizes both, giving the stated relations.

For every $y_j$, $y_j^*J_1 A y_j=(\bar y_j)^T J_1\bar y_j=0$, since $J_1D_1=J_1$ and a skew-symmetric matrix has zero bilinear quadratic form. Similarly $y_j^*J_2 B y_j=0$.

## The third condition and repeated phases

The matrix $D_1^*J_3 D_2$ has just two nonzero entries: $-\bar\eta\xi$ in position $12$ and $1$ in position $21$. They have equal modulus, so this matrix is a phase times a traceless Hermitian matrix $H$ (choose the square of the phase to be $-\bar\eta\xi$). Consequently $y_j^*A^*J_3 B y_j$ is that common phase times $\lambda_j r_j$, where
$$
 r_j=(\bar y_j)^*H\bar y_j\in\mathbb R .
$$
Since $H$ and $A^*J_3 B$ are traceless, $\sum_j r_j=0$ and $\sum_j\lambda_j r_j=0$. Any set of at most three distinct points on the unit circle is affinely independent over the reals (a real line meets a circle in at most two points). Grouping equal phases shows that the sum of the $r_j$ in each group is zero.

Within an equal-phase group, a real orthogonal basis change preserves both relations for $S,T$. The matrix of $H$ on the conjugate basis vectors of that group is Hermitian with real part a real symmetric matrix of trace zero. A real orthogonal basis change zeros its diagonal: choose a unit vector with zero quadratic form between its extreme eigendirections and proceed by induction on the orthogonal complement. The imaginary skew part has zero quadratic form on real coordinates. Thus all individual $r_j$ can be made zero, keeping the first two forms hollow. Adjoin $e_0$ to these three vectors. This is the required hollow orthonormal basis.

The theorem turns the one-way test into feasibility of six real quadratic equations in a single projective vector. Failure in both directions is necessary for an unrestricted counterexample. The proof uses unitarity of the original encodings; it does not supply a Bob reply on an arbitrary nonunitarily filtered branch.

Run `python3 complete_hollow_basis.py` with NumPy for numerical constructions from a supplied hollow ray. The fixtures exercise the row-phase symmetrization, a rotation within a repeated-phase block, and a change to a non-coordinate starting ray. The program checks all conditional inner products against its stated tolerance. Exactness follows from the proof rather than that tolerance. The [Lean audit](lean/) records the cofactor identities and quaternion compression signs verified in Lean 4.19.0.

On a dense strict chart the [eight-idempotent sign test](hollow-section.md) classifies the entire one-way measurement: either there is no hollow ray, or there are exactly two disjoint hollow bases.
