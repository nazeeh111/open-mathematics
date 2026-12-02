# Phase constraints of the Bell-encoded MDS ansatz

Use the additive label group $G=\mathbb F_2^4\times\mathbb F_3^4$. Over each of $\mathbb F_4$ and $\mathbb F_9$, encode parameters $(a,b)$ as $(a,b,a+b,a+\omega b)$. The basis is $1,\omega$, with $\omega^2+\omega+1=0$ in characteristic two and $\omega^2+1=0$ in characteristic three. A label with coordinates $(x,z)$ specifies $W=X^xZ^z$ in each factor. Use the Bell vector whose coefficient matrix with the second site as row is $W/\sqrt{6}$.

For $g\in G$, write $c=c(g)$, and let $d=c(\delta)$ for $\delta\ne0$. Define the derivative function $D_\delta(g)=\lambda(g+\delta)\overline{\lambda(g)}$, with every $\lambda(g)$ of unit modulus. This modulus is a necessary condition for a pure AME state in the Bell-code subspace, after scaling the coefficient vector by $36$. Indeed, any cut keeping two intact pairs and discarding the other two is a bijection between complete label bases by the MDS property. Its singular values are the absolute values of the amplitudes.

## Balanced-cut equations

At a split pair, tracing out the first site gives the product $W_{\rm new}W_{\rm old}^\dagger$. Up to a displacement-only factor this gives a character with exponent $-d_zc_x$ in each prime factor. Tracing out the second site gives $W_{\rm new}^{T}\overline{W}_{\rm old}$ and the exponent $-d_xc_z$. The respective residual orthogonal Weyl operators depend only on $d$. Signs and exponents below use this convention with $\chi_p(t)=\exp(2\pi i t/p)$.

- An all-split cut requires the sum of $D_\delta$ multiplied by the product of the four chosen split characters to vanish. Distinct displacements give distinct tensor products of residual Weyl operators.
- A cut with one intact pair $L$, one absent pair $R$, and two split pairs imposes $d_R=0$ on surviving terms. The intact bra and ket labels fix $c_L$ and $d_L$. With $d_R=0$, the MDS property makes $d_L$ determine $d$ uniquely, so the sum of $D_\delta$ multiplied by the two chosen split characters must vanish on each fibre of $c_L$. Fourier inversion on the intact-label group makes these fibre equations equivalent to vanishing at every character obtained by adding a linear functional of $c_L$ to the two split characters.
- A cut with two intact pairs imposes the flat modulus condition already described.

The zero-displacement contributions equal the desired identity in each cut. Therefore these equations plus unit modulus are sufficient inside this Bell-encoded ansatz. The [frequency audit script](bell_constraints.py) enumerates the forbidden Fourier characters.

## A Bell-specific purity constraint

Across the eight-qubit versus eight-qutrit split, the Bell-code basis factors into orthonormal bases for the individual prime dimensions. The reduced state on the qubits is represented in this basis by the $16\times16$ Gram matrix
$$
R_{s,t}=\frac1{1296}\sum_{b\in\mathbb F_3^4}\lambda(s,b)\overline{\lambda(t,b)}.
$$
In particular $R_{s,s}=1/16$. For pure-qubit displacements $u\in\mathbb F_2^4$, the forbidden full-code frequencies with qutrit character zero give Fourier zeros for the function $t\mapsto R_{t+u,t}$.

The exact audit finds that for 12 of the 15 nonzero displacements, all 16 qubit Fourier frequencies are forbidden. The remaining displacements are $0111$, $1001$, and $1110$. Their allowed Fourier frequencies $k$ satisfy $k\cdot u=1,0,0$, respectively. Since $R$ is Hermitian, restricting the Fourier support to $k\cdot u=1$ forces $R_{t+u,t}$ to be purely imaginary, while restricting it to $k\cdot u=0$ forces it to be real.

The three exceptional displacements and zero form a two-dimensional subspace. Consequently $R$ is block diagonal on its four cosets, each of size four. Scale any block by 16 to make its diagonal entries one. Every triangle then has one purely imaginary edge and two real edges, so the real part of the triple product in the corresponding $3\times3$ determinant vanishes. Positivity requires the sum of its three squared edge magnitudes to be at most one. Summing over the four triangles gives a bound of two on the sum over the six squared edge magnitudes. Each scaled block has squared Hilbert–Schmidt norm at most eight. Hence
$$
\operatorname{Tr}(R^2)\le \frac{4\cdot8}{16^2}=\frac18.
$$
The Schmidt rank of a Bell-encoded witness across the qubit–qutrit split must therefore be at least eight. This applies to arbitrary complex phases on this fixed Bell support.

Run `python3 -B bell_constraints.py` to reproduce the frequency assertions. Every nonzero displacement retains some allowed frequencies, so the per-displacement Fourier support constraints alone do not rule out the ansatz. The derivatives would also have to come from a common unimodular function.
