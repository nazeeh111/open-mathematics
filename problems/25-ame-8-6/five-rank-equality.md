# Five binary sites when the five-trit rank reaches 27

Fix a bit–trit splitting of five sites of a hypothetical AME(8,6). If their trit marginal has rank 27, the bit marginal on **all five sites** is exactly maximally mixed. The joint five-site state has logarithmic negativity exactly one bit between all its bits and all its trits. The conclusions below are conditional on this rank equality.

## Decoding the trits

Denote the five bits by B and the five trits by T. The joint state on BT is a flat rank-216 state because its complementary three quhexes are maximally mixed. Tracing any one trit out of the trit state gives the flat rank-81 state on four trits, so the five-trit rank is at least 27. At equality purify the trit state with a 27-dimensional reference. After omitting one trit, the four remaining trits and the complementary reference-plus-single-trit system each have dimension 81. The four-trit state is flat, so the reference-plus-trit state is also flat. In particular the original trit state is flat on its 27-dimensional support.

Write $V:L\longrightarrow T$ for an isometry onto this support, with $d=\dim L=27$. Maximal entanglement in the preceding purification shows that for every site $j$, the vectors $\sqrt3\langle s|_{T_j}V|k\rangle$, indexed by $s=1,2,3$ and an orthonormal basis $k$ of L, are orthonormal on the remaining four trits. They define a unitary $W_j:L\otimes\mathbb C^3\longrightarrow T_{\bar j}$, giving the exact erasure identity
$$
 \operatorname{Tr}_{T_j}(V X V^*)=W_j(X\otimes I_3/3)W_j^* .
$$
This holds also with a reference by linearity. The joint state on BT is supported on $B\otimes V(L)$. Decode it there into $P/(8d)$ on $B\otimes L$, with P a rank-$8d$ orthogonal projection. Tracing out the bit and trit at site $j$ gives the flat four-quhex state. Applying the erasure identity and undoing $W_j$ gives $\operatorname{Tr}_{B_j} P=I_{B_{\bar j}L}/2$ for each $j$.

## Tracelessness of every spectator coefficient

The following calculation works for any positive integer d with such a projection. Set $M=4P-I$ and expand in products of the Hermitian Pauli matrices $I,X,Y,Z$ on B, with Hermitian matrix coefficients on L. The five partial-trace constraints imply that every term of M has weight five. Projector idempotence gives
$$
 M^2=2M+3I.
$$
A product of two weight-five Pauli strings can have weight five only if their factors differ at every site. Such strings anticommute, since there are five sites. In $M^2$ each unordered pair of these strings therefore contributes their Pauli product times the commutator of their two spectator coefficients. Taking the trace on L kills every such contribution. Comparing the weight-five terms on both sides gives $\operatorname{Tr}_L M=0$, hence
$$
 \operatorname{Tr}_L P=(d/4)I_{32}.
$$
The normalized five-bit state is $I_{32}/32$. Since the trit marginal has entropy $\log_2 27$ and the joint entropy is $\log_2 216$, their quantum mutual information is exactly two bits.

## Partial-transpose spectra

On any selected subset S of the five bits, partial transpose followed by conjugation by $Y^{\otimes |S|}$ changes the sign of every nonidentity Pauli at each selected site. It sends $P$ to $P$ for even $|S|$ and to $I/2-P$ for odd $|S|$. The even partial transposes are positive. The odd partial transposes have eigenvalues $+1/2$ and $-1/2$, with multiplicities $24d$ and $8d$. Normalizing by $8d$ gives trace norm 2 in the odd case. Taking all five bits gives logarithmic negativity $\log_2 2=1$ across bits versus trits, since the local trit isometry preserves the nonzero spectrum of the bit partial transpose.

## Exclusion of two computational branches in odd spectator dimension

Suppose P has an orthonormal basis of codewords, each supported on at most two vectors of a common product basis on the five individual bits and L. Fix any erased bit. Tracing it out from a pure codeword gives a density matrix of rank at most two. The $8d$ such density matrices sum to $I/2$ on a $16d$-dimensional space. Each is bounded above by $I/2$, so it has rank two with both eigenvalues $1/2$. Their supports are pairwise orthogonal and resolve the full space. Thus each codeword has exactly two branches, with equal squared amplitudes and opposite values of the erased bit. Their surviving basis strings must differ. This holds for every erased bit, so both branches have complementary five-bit strings. For each spectator symbol and each erased bit, the surviving four-bit strings are covered exactly once across all branches.

At each spectator symbol the indicator $f$ of selected five-bit strings consequently satisfies $f(z)+f(z\oplus e_j)=1$ for every z and every bit j. Its support is precisely one of the two parity classes of the binary cube. Since each codeword pairs complementary five-bit strings of opposite parity, the two classes have equal total size across all symbols. They have 16 strings per symbol, so the spectator dimension must be even. This excludes this branch model at $d=27$. The unrestricted projector equations allow coherent superpositions with more branches; their feasibility at $d=27$ remains open.

## Divisibility of binary symmetry sectors

Let $E$ be any projection on the five qubits such that $E\otimes I_L$ commutes with $P$. Their product is a projection, so its trace is an integer. The flat five-bit marginal gives that trace exactly as $27\operatorname{rank}(E)/4$. Thus the rank of every such binary sector is divisible by four. This applies in particular to each eigenspace of any bit-only symmetry, and to each common eigenspace of commuting symmetries.

For example, cyclic permutation of the five qubits fixes two computational words and has six other orbits of length five. A nontrivial fifth-root eigenspace has dimension six. The rank-27 case therefore excludes this cyclic symmetry acting on the bits alone. Likewise, in any bit product basis, join two five-bit strings when their off-diagonal block of $P$ on $L$ is nonzero. Projection onto each connected component commutes with $P$, so every component has size divisible by four. This rules out all projectors with only antipodal off-diagonal blocks, even with unrestricted spectator matrices.
