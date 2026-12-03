# Ternary rank required in every six-site marginal

Let P be any rank-36 projector on six quhexes such that $P/36$ has flat four-site marginals. Under **any** sitewise bit–trit splitting, its six-trit marginal $\tau$ satisfies
$$
\operatorname{Tr}\tau^2\le 7/90,\qquad \operatorname{rank}\tau\ge13.
$$
This applies to every six-site reduction of an unrestricted AME(8,6), because its complementary pair is flat. In particular the six-site code cannot lie in a ternary rank-nine code even with arbitrary entanglement with the six bits.

Purify $P/36$ using a reference R of dimension 36. The reference together with any pair of physical sites is flat since its complement of four sites is flat and has the same dimension. Thus any nonidentity bit Pauli u of weight at most two obeys $P(u\otimes I)P=0$ by taking matrix entries on R. As a first counting bound, the 19 translates by the identity and single-bit Paulis have pairwise orthogonal rank-36 ranges in the space of dimension $64\operatorname{rank}\tau$. This already excludes ternary ranks at most ten.

## Six-bit Pauli translation bound

Index the 4096 binary Pauli labels (scalar phases ignored) by $u\in(\mathbb F_2^2)^6$. Write $P_u=(u\otimes I)P(u^*\otimes I)$ and $f(u)=\operatorname{Tr}(P P_u)/36$. It has $f(0)=1$ and vanishes at weights one and two. Its Fourier coefficients are nonnegative: the matrix with entries $f(u-v)$ is the Hilbert–Schmidt Gram matrix of the translates divided by 36, and the characters diagonalize it.

Let $K_j(i)$ denote the coefficient of $z^j$ in $(1+3z)^{6-i}(1-z)^i$. This is the sum of the weight-j characters evaluated at any label of weight i: at a nonzero coordinate the three nontrivial character values sum to minus one. Define
$$
F(i)=10+6K_1(i)+3K_2(i)+K_3(i)+K_6(i).
$$
Its values in order of increasing weight are $1792,256,256,0,0,0,0$. Since the nonconstant Fourier coefficients in this polynomial are positive, $10\sum_u f(u)\le\sum_u f(u)F(|u|)=1792$. On the other hand, summing over the Pauli conjugations gives $\sum_uP_u=64I\otimes\operatorname{Tr}_{\rm bits}P$. Hence $\sum_u f(u)=64\cdot36\operatorname{Tr}\tau^2$, proving the bound. The rank follows from $1\le\operatorname{rank}(\tau)\operatorname{Tr}\tau^2$.

## Complementary purity check

Set $t_k=9\cdot2^k$ times the mean purity of all six trits together with k bits. The complementary reference-plus-bits subsystems give $t_4=1$, $t_5=4$, $t_6=16$. The coefficients $a_j=\sum_{k=0}^j(-1)^{j-k}{j\choose k}t_k$ are nonnegative. To see this, expand the density operator in normalized bit Paulis and any trace-orthogonal trit Weyl basis. Multiplication of a reduced purity by its subsystem dimension produces a sum of squared expectations. Binomial inversion cancels all bit supports except those of size j, with the same positive prefactor throughout and free trit support. In particular
$$
a_6=7-10t_0-36a_1-45a_2-20a_3\ge0.
$$
As $t_0=9\operatorname{Tr}\tau^2$, this recovers the same rational bound. The [arithmetic verifier](six_sector.py) checks both certificates.

## An entanglement witness

If the joint state $\sigma=P/36$ has positive partial transpose across the bits and trits, the stronger bound $\operatorname{Tr}\tau^2\le7/108$ holds, forcing ternary rank at least 16. In particular, ternary ranks 13 through 15 would require negative partial transpose.

Conjugate the bit-partial transpose by the product of the six Pauli Y operators and denote the result by $\theta(\sigma)$. On each qubit this is the map $M\mapsto I\operatorname{Tr}M-M$. Expanding the product and using the partial trace on every term gives
$$
9\operatorname{Tr}[\sigma\theta(\sigma)]
=\sum_{k=0}^6(-1)^k{6\choose k}t_k/2^k
=7/16-3t_0/4-3a_1-15a_2/4-5a_3/2.
$$
A positive partial transpose makes the left side nonnegative. More generally let $\mathcal N$ be the sum of the absolute values of the negative eigenvalues of the partial transpose. Since $0\preceq\sigma\preceq I/36$, the same left side is at least $-\mathcal N/4$. Consequently $\mathcal N\ge\max(0,27\operatorname{Tr}\tau^2-7/4)$.

## Binary purity and mutual information

Write $p_k$ for the average purities of k-bit subsets in the six-bit marginal b. Positivity of the product of the six local antisymmetrizers in two copies gives
$$
0\le\sum_{k=0}^6(-1)^k{6\choose k}p_k=p_6-6p_5+3/16 .
$$
Here $p_k=2^{-k}$ through k=4. Also $p_5\ge p_6/2$: purify b and take the reference together with the missing qubit. The purity of this joint system is at least one half the purity of the reference, by Hilbert–Schmidt orthogonal projection onto the identity on the qubit. Consequently $p_6\le3/32$. The bit–trit mutual information of $P/36$ is at least $\log_2(80/21)$ bits, since each marginal entropy is bounded below by its Rényi-2 entropy and the joint entropy is $\log_2 36$.

The elementary Delsarte objective above is optimal for its stated relaxation. Set $f(0),\dots,f(6)$, now indexed by weights, to $1,0,0,1/15,1/27,2/45,2/45$. Its Fourier coefficient at zero is $896/5$, and its Fourier coefficients indexed by weights one through six are $0,0,0,128/135,256/135,0$. Thus f satisfies the translation-positivity tests and saturates the dual bound. Whether these moments are realized by a projector is a distinct question. A [separate product-vector argument](six_cws.md) further restricts separable codes.

The [Lean arithmetic proof](lean/SixSector.lean) checks the purity implication and the equality case from the support-energy identity. The operator and complementary-purity derivations above are written proofs. The [exact rank-13 relaxation](six_ancilla.md) attains the numerical ceiling on rational moments.
