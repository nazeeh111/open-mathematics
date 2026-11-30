# One-way verification of any chosen label

In every orthogonal ququart maximally entangled triple, **any designated label can be perfectly separated from the other two together**. The parties each measure an orthonormal basis. Alice sends her basis index, and Bob accepts the designated label exactly when the two indices agree. The construction also works with the parties reversed. The accepting effect is a rank-four projector of the smallest possible trace among separable effects accepting that label with probability one.

## Simultaneous zero diagonals

A normal complex matrix with spectrum invariant under negation, including multiplicities, admits an antiunitary involution $C$ with $CWC=-W^*$. Pair orthonormal eigenvectors of opposite nonzero eigenvalues, let $C$ exchange each pair and conjugate the coefficients, and choose ordinary conjugation on the zero eigenspace. Every ray preserved by $C$ has zero expectation of $W$: its coefficients on the paired eigenvectors have equal moduli.

Any two antiunitary involutions $C,D$ preserve the rays of some common orthonormal basis. The product $L=CD$ is unitary and $CLC=L^*$. Because $C$ is antilinear, each eigenspace of $L$ is invariant under $C$. The $C$-fixed vectors there span it over the complex numbers, by the decomposition into fixed real and imaginary parts. Apply real Gram–Schmidt on this fixed space. Every resulting basis vector $x$ satisfies $Cx=x$ and $Dx=CLx=\bar\lambda x$ for its eigenvalue $\lambda$. This works also for repeated eigenvalues. Applying this construction to the two individual spectral pairings gives a common zero-diagonal basis for any two such normal matrices.

Normalize the designated encoding to $I$ by a common left unitary. The other encodings $W,V$ are traceless four-dimensional unitaries. Their spectra are invariant under negation: in the degree-four characteristic polynomial the cubic coefficient vanishes by tracelessness, and the linear coefficient vanishes because the sum of the inverse eigenvalues is the conjugate of their sum. The polynomial is even. Thus the common basis $x_a$ just constructed satisfies
$$
 \langle x_a,W x_a\rangle=\langle x_a,V x_a\rangle=0\qquad(1\le a\le4).
$$

Alice measures the conjugate basis and Bob the basis itself in the normalized output coordinates. On label $I$, the two indices agree with probability one. On $W$ and $V$, the diagonal amplitudes vanish. In particular the test rejects every coherent superposition of the two undesignated states as well. The accepting projector is the sum of the four orthogonal product projectors onto $\bar x_a\otimes x_a$. For any positive separable effect $M$, a normalized ququart maximally entangled state has expectation at most $\operatorname{tr}(M)/4$, by its largest squared Schmidt coefficient on each positive rank-one product summand. Thus trace four is minimal. For a Bob-first test use the transposed encodings. The protocol uses one copy and no additional shared entanglement.

## The information lost on rejection

The other two conditional Bob vectors on Alice outcome $a$ have inner product $\langle x_a,W^*Vx_a\rangle$. Their global orthogonality before Alice's measurement only forces the sum of these four numbers to be zero. They need not vanish separately.

For instance, in the [feedback example](monomial.md) use $I$, $W=X\oplus zZ$, and $V=Z\oplus z^2X$, with $z=(3+4i)/5$ and Pauli matrices $X,Y,Z$. Use the two eigenvectors of $Y$ separately in each block. Both $X$ and $Z$ send each such vector to its orthogonal partner up to phase, so the test isolates $I$ perfectly. On each measured block and sign, $Wx_a$ and $Vx_a$ describe the very same ray. After this choice of Alice measurement even a global readout cannot recover which of those two labels was present. The three possible designated-label tests therefore do not by themselves give a single perfect three-label protocol.

## Numerical reproduction

Run `python3 check_binary_label.py` with NumPy and SciPy. This numerical
construction tests every designated label, in both communication directions,
on the exact strict-chart input (evaluated numerically) and on a fixture with
repeated eigenvalues. It builds the two antipodal antiunitary frames from unitary
Schur decompositions and simultaneously diagonalizes their real symmetric forms.
Direct checks cover all joint outcome probabilities, accepting-projector trace
four, and annihilation of the undesignated subspace. The numerical tolerance is
reported by the program; exact existence and the minimum separable trace follow
from the proof above, rather than floating-point verification.
