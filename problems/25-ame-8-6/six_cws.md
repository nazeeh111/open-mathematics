# An eightfold denominator constraint on six-qubit graph measurements

Let $\rho$ be any mixed state on six qubits whose four-qubit reductions are maximally mixed. Measure it in the common eigenbasis of any maximal commuting binary Pauli group. If all outcome probabilities are rational with common denominator $D$, then **8 divides $D$**. The state may have off-diagonal entries in that basis.

Consequently a rank-36 six-quhex projector with four-uniform normalized state cannot be block diagonal in any fixed binary stabilizer basis under a sitewise qubit–qutrit splitting. Indeed its blocks on the six trits would be projectors of integer ranks, whose sum is 36. The bit measurement probabilities would have common denominator 36. This excludes, in particular, a 36-dimensional pure distance-three code spanned by products of bit graph-basis words with arbitrary trit states. The binary and ternary word choices may be correlated nonlinearly. For a hypothetical AME(8,6), each six-site reduction is exactly such a normalized rank-36 projector by the Schmidt decomposition; the conclusion constrains its coherences, leaving unrestricted existence open.

## Short proof using five of the qubits

Trace out one qubit, leaving a four-uniform five-qubit state b. In its Pauli expansion $32b=I+X$, every term in X has weight five. The antiunitary spin flip $J=Y^{\otimes5}$ followed by complex conjugation reverses all these terms, so $b+JbJ^{-1}=I/16$.

The subgroup H of the measured six-qubit stabilizers acting trivially on the erased qubit has dimension h at least four: restriction to one qubit's Pauli label has binary rank at most two. On the other five qubits its simultaneous eigenspaces have dimension $2^{5-h}$, with $h=4$ or 5. Their outcome probabilities are sums of the original probabilities. Spin flip acts on each Pauli by a fixed sign, hence permutes the character labels by a translation s. The corresponding probabilities obey
$$
p_y+p_{y+s}=2^{5-h}/16.
$$
If s is nonzero, pair the labels related by this translation. If s is zero all labels are individually uniform. Either way there is a coarsening to eight outcomes each of probability 1/8. This proves the divisibility and a quantitative form: any empirical histogram of 36 equally weighted labels differs from the true measurement distribution in total variation by at least $1/18$. Indeed each of the eight coarsened counts differs from 36/8 by at least one half, and total variation cannot increase under coarsening.

This proof still works when only H, a fixed rank-four commuting Pauli group on five of the bits, is measured. In particular a rank-36 four-uniform quhex projector cannot commute with all four such operators tensored with identity on the remaining factors: its sector probabilities would be integer block ranks divided by 36. One-site changes to a branch on the erased bit do not evade this version.

For the normalized rank-36 six-quhex projector this also bounds the disturbance caused by the measurement. Let $D_y$ denote one of the eight coarse measurement projectors, including identity on the trits and any unmeasured factors. Each positive contraction $D_y P D_y$ has trace $36/8=4.5$. Eigenvalues in [0,1] of this sum have squared sum at most $4+1/4$, by convexity. Thus pinching P into the eight blocks loses at least $36-8(4+1/4)=2$ in squared Hilbert–Schmidt norm. The complete binary stabilizer measurement refines this pinching, so for its dephasing channel $\Delta$ the physical state satisfies $\|P/36-\Delta(P/36)\|_F^2\ge 1/648$.

## Independent exterior-algebra proof

Label the eigenstates by characters $x\in V=\mathbb F_2^6$ of the six independent stabilizer generators. At site i, conjugation by its X and Z Pauli permutes the labels by adding respective syndrome vectors $a_i,b_i\in V$. The commutation of the six stabilizer generators gives
$$
 \sum_{i=1}^6 w_i=0,\qquad w_i=a_i\wedge b_i\in\bigwedge^2 V .
$$
In coordinates the coefficient of each basis two-vector is the binary symplectic inner product of the corresponding pair of generator rows. This argument applies directly to every stabilizer basis, without changing the physical sites.

For a pair i,j the space $L_{ij}=\operatorname{ann}\langle a_i,b_i,a_j,b_j\rangle\subset V^*$ indexes precisely the stabilizer products supported in the complementary four qubits. Measuring independent generators of this subspace gives uniform, independent eigenvalue bits: every nonidentity product has zero expectation by four-uniformity and Pauli tracelessness. Thus each of their $2^{\dim L_{ij}}$ possible joint outcomes has total probability $2^{-\dim L_{ij}}$. The same outcomes are linear functions of x (choose the character origin once). The dimension is at least two. A dimension of three or more implies $8\mid D$ immediately.

Suppose all fifteen dimensions are two, and write $n_x=D\Pr(x)$. Then $4\mid D$. Suppose $D/4$ is odd. Each quotient defined by $L_{ij}$ has four classes of odd total integer mass. Define the symmetric binary form
$$
 B(l,m)=\sum_x n_x l(x)m(x)\pmod 2 .
$$
For each nonzero l in any $L_{ij}$ its diagonal value $B(l,l)$ is zero, since two odd classes contribute. The diagonal of a symmetric form is linear in characteristic two, so B restricts to an alternating form on the span of all the planes. Extend that restriction to an alternating form on all of $V^*$ by extending a basis. For any basis l,m of any of the fifteen planes, $B(l,m)=1$, since only their $(1,1)$ class contributes.

Fix a volume form on V. Contraction into it maps $w_i\wedge w_j$ to the nonzero element of $\bigwedge^2 L_{ij}$, namely $l\wedge m$. In fact the four vectors defining $w_i\wedge w_j$ are independent, and extending them to a basis gives this identity directly. All nonzero determinant scalars are one in the binary field. Evaluation of B after contraction is a single linear functional on $\bigwedge^4V$ which takes value one on **each** $w_i\wedge w_j$. But for fixed i these five elements sum to zero since $w_i\wedge w_i=0$ and $\sum_j w_j=0$. Their values would sum to one. This contradiction proves the divisibility.

The same proof applies to $2m$ qubits with all $(m+1)$-site marginals flat for odd $m\ge3$. Use erased sets of size $m-1$; their annihilators again have dimension at least two. Wedge the sum of the site two-vectors with the product for any fixed $m-2$ sites. The remaining $m+2$ summands form an odd family, giving the same contradiction.

## Independent finite replay

The [checker](six_cws.cpp) constructs all $2^{15}$ labeled simple graphs on six sites. There are 5712 in which every erased pair has four independent binary syndrome vectors. For each such graph it directly constructs all 60 incidence rows for the four cosets of each of the fifteen pair spaces and solves the odd-occupancy equations by binary elimination. Every matrix has rank 16 and every augmented system is inconsistent. The other graphs have at least one quotient of dimension at least three. Run from this directory:

```sh
c++ -std=c++17 -O3 six_cws.cpp -o /tmp/ame25-six-cws
/tmp/ame25-six-cws
```

## Distance-three product-branch codes also miss dimension 35

Let a pure distance-three code on six quhexes admit an orthonormal basis $|g_{x_a}\rangle\otimes|t_a\rangle$, where the binary vectors are words of one stabilizer basis. Ternary vectors and repeated binary labels are unrestricted. Purity and error detection give zero expectation of every nonidentity Weyl of weight at most two on each codeword, and zero transition between distinct codewords for every Weyl on a fixed pair. Thus the binary seed has flat two-site marginals. Each pair's binary error-syndrome space H has dimension four (otherwise there is a binary two-site stabilizer). For each of its four cosets the number of labels, counted with multiplicity, is at most nine.

Indeed, apply to each word in a coset a binary Pauli on the pair moving its binary label to a fixed common representative. Independently apply any of the 81 ternary pair Weyls. The resulting vectors are all orthonormal by the distance and purity equations, since every product of errors tested acts on that same pair. They now share one binary factor and lie in a ternary space of dimension 729. This proves the capacity nine.

If the code had 35 words, each quotient would have three counts nine and one count eight. The missing class equals the projection of $s=\sum_a x_a$ into $V/H$: nine complete copies of the four-element quotient sum to zero, leaving the class of the missing word. Adding the single **virtual** label s to the multiplicity list therefore makes all pair coset counts nine simultaneously. This contradicts the odd-occupancy identity already proved. Dimension 36 fails by the same identity directly, and larger dimensions violate the capacity bound. Hence every code in this family has dimension at most 34.

## Product rays without a binary stabilizer assumption

For a pure six-quhex distance-three code C and each binary ray b, define $T_b=\{t:b\otimes t\in C\}$. These are ternary subspaces, and **different binary rays have orthogonal ternary subspaces**. Indeed, if $b\otimes t,c\otimes s\in C$ and $\langle t|s\rangle\ne0$, apply the code condition to a binary operator E on a pair and identity on trits. Cancellation gives $\langle b|E|c\rangle=(\operatorname{Tr}E/4)\langle b|c\rangle$. Applying the same argument on each diagonal, the entire span of b and c detects all two-qubit errors purely. A pure six-qubit distance-three code has dimension at most one, by the exact SDP bound in [Anglès Munné and Huber, equation (40)](https://arxiv.org/html/2603.19901v1#S4.SS2). Thus b and c represent the same ray. Each $T_b$ in turn is a pure six-trit distance-three code of dimension at most nine, by the pair error-orbit dimension bound.

If the normalized projector on C is separable across the six bits and six trits, its support is spanned by product vectors, by positivity of the separable summands. The orthogonality just proved makes the span an orthogonal sum of $b\otimes T_b$. Conversely any such direct-sum projector is separable. In particular the trit marginal of a separable normalized rank-36 code projector must itself be a flat rank-36 state: it is the sum of the mutually orthogonal ternary projectors divided by 36.

The binary occupancy bound 34 is exact as a relaxation. The verifier gives 64 nonnegative integer counts summing to 34 for labeled graph 1880, with no pair coset exceeding nine. It checks every count directly. Choosing compatible ternary vectors is an additional requirement.

## Typical splittings force entanglement

Every six-site marginal of an AME(8,6) has negative partial transpose across the bit–trit split for almost every local identification, simultaneously for all 28 marginals. To see this, fix one nonzero vector v in the support of a six-site marginal. The matrix of v across the six bits and six trits has rank 64 after a generic product of six local $U(6)$ changes of basis. Indeed at least one product-basis coefficient is nonzero. Local rank-one linear maps can retain this coefficient and send its local factors to six vectors each of Schmidt rank two. The resulting bit–trit matrix has rank 64. Thus some 64-row minor is a nonzero polynomial in the local matrix entries. It cannot vanish identically on the product of the unitary groups: a holomorphic polynomial vanishing there vanishes on the complex general linear groups, for example by analytic continuation of one-parameter unitary subgroups and polar decomposition. Its unitary zero set has Haar measure zero.

The reduced trit state of the entire support therefore also has rank at least 64, whereas the joint six-site rank is 36. A positive-partial-transpose state must have rank at least the rank of either reduced state. For completeness it obeys $\sigma\preceq I\otimes\sigma_T$, since the reduction map $X\mapsto I\operatorname{Tr}X-X$ composed with transpose is completely positive (its Choi matrix is identity minus swap). Whiten $\sigma_T$ on its range by an invertible local filter to obtain an operator of the same rank bounded by identity and of trace $\operatorname{rank}\sigma_T$. This proves the rank claim. Taking the union of the 28 measure-zero exceptional sets proves simultaneous negativity.

There is also a test on a particular splitting. If two six-site states with disjoint omitted pairs are PPT, their trit marginals have entropy at most $\log_2 36$ by the same rank bound. Their four-site trit intersection has entropy $\log_2 81$. Strong subadditivity then bounds the entropy of all eight trits by $\log_2(36^2/81)=4$. If this entropy exceeds four bits, the omitted pairs of PPT six-site states must be pairwise intersecting. There are at most seven such pairs, since a family of pairwise intersecting edges is a star or a subfamily of a triangle.
