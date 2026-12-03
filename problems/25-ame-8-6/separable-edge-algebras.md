# Interaction algebras of disjoint omitted pairs

Use a fixed bit–trit identification at each site. Call a pair marked if the complementary six-quhex marginal is separable across its bits and trits. Three vertex-disjoint marked pairs are impossible.

For two disjoint marked pairs the [flat-rank argument](separable-pairs.md) gives identical nonzero eigenvalues $1/16$ for the eight-trit state. Purify it by a reference $R$ of dimension 16. For a marked trit pair $i$, the joint state on $Ri$ has the spectrum of the complementary six trits. Its support projector $P_i$ therefore has rank 36 and $\operatorname{Tr}_iP_i=36I_R/16$. For disjoint marked pairs $i,j$, lift the projectors to $Rij$. Then
$$
\operatorname{Tr}(P_iP_j)=16(36/16)^2=81.
$$
Their common range contains the support of the marginal on $Rij$, whose complementary four trits are flat of rank 81. Equality forces commutation. Indeed on the orthogonal complement of the common range the squared Hilbert–Schmidt norm of the product equals its trace there, which vanishes.

Expand each $P_i$ in matrix units on its trit pair. Its coefficients on $R$ generate a unital finite-dimensional complex star algebra $A_i$. Comparing coefficients in the commutator on disjoint pairs shows $[A_i,A_j]=0$. On each simple summand of $A_i$ in its representation on $R$, it acts as $M_n\otimes I_m$. The projector $P_i$ acts there as a projection on $\mathbb C^n\otimes\mathbb C^9$ repeated $m$ times. The partial trace formula gives that smaller projection rank $36n/16=9n/4$. Hence every occurring $n$ is divisible by four.

If there were three disjoint marked pairs, the three commuting algebras would act jointly through their tensor product. This is a direct sum of full matrix algebras of sizes $n_1 n_2 n_3$. Every nonzero representation has dimension at least 64, contradicting $\dim R=16$. For exactly two disjoint pairs the same calculation forces a single block, of size $4\cdot4$, with multiplicity one. The two coefficient algebras then act as mutually commuting full four-dimensional matrix factors.

## A second check of the three-edge path obstruction

The [path argument](separable-pairs.md) produces four commuting Hermitian sign operators $S_1,\dots,S_4$ on four qubits. Its spin-flip step shows that the singles and the six pair products have only weight-four Pauli components. Here is an independent dimension count from that point. Put $U_0=I$ and $U_i=S_i$. Fix a single output qubit $a$. For unequal indices $\operatorname{Tr}_a(U_i^*U_j)=0$, since each Pauli term is traceless on $a$. Attach a fresh qubit $a'$ and define maps from the remaining three qubits by
$$
 V_i z=(U_i\otimes I_{a'})(|\Phi^+\rangle_{aa'}\otimes z).
$$
Bell contraction gives $V_i^*V_j=\frac12\operatorname{Tr}_a(U_i^*U_j)=\delta_{ij} I_8$. The five images would occupy 40 dimensions of a 32-dimensional space. This contradiction agrees with the independent count of Pauli expectations in the path proof.
