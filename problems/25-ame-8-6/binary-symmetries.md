# At most five independent projective product involutions

Any elementary abelian 2-group of **projective product-unitary symmetries** of an AME(8,6) has rank at most five, hence order at most 32. Its elements are tensor products of single-site unitaries that preserve the state up to phase, identified when their products differ by a scalar. The local factors of different elements may anticommute. The same bound holds for an elementary abelian group of projective invertible local symmetries: choose local involutive representatives with determinant of modulus one and apply the [polar-decomposition argument](biased-parity.md#invertible-local-changes-of-a-symmetry) to each element. For locally commuting factors the [diagonal argument](biased-parity.md) gives the stronger rank bound two.

## Reduction to an eight-coordinate binary additive code

Write the group $G$ as a vector space over $\mathbb F_2$. Each local projective factor has order dividing two, so choose a representative that is a Hermitian involution. Only a local sign is ambiguous. For $g,h\in G$ the commutator of the two representatives on site $i$ is $(-1)^{B_i(g,h)}I$. Indeed the commuting projective tensor products have scalar commutators at each site, and conjugating an involution multiplies it only by $\pm1$ if the commutator is scalar. The signs are independent of the representatives. The scalar commutator identities make $B_i$ alternating and bilinear. The global commutator is $+I$ since each product preserves the same ray, so $\sum_i B_i=0$.

Each $B_i$ has rank zero or two. An anticommuting pair of local involutions can be put in the form $Z\otimes I_3,X\otimes I_3$: the second maps the two eigenspaces of the first unitarily onto one another. Any matrix commuting with both then acts only on the three-dimensional multiplicity space. If $B_i$ had rank at least four, a second anticommuting pair could be chosen in the symplectic orthogonal complement of the first. Two involutions on a three-dimensional space cannot anticommute because their positive and negative eigenspaces would be exchanged and have equal dimensions.

* For rank two, map $G$ linearly to $\mathbb F_2^2$ by choosing symplectic coordinates on $G/\operatorname{rad} B_i$. The ordinary qubit commutator form on the image pulls back to $B_i$. A nonradical element anticommutes with some local involution and is traceless. A radical element acts as $I_2\otimes V$ with $V$ a three-dimensional involution and has nonzero trace.
* For rank zero, map the local determinant sign bit to a fixed line in $\mathbb F_2^2$. This is linear: the representatives commute, their product is Hermitian, and the remaining sign ambiguity has determinant one in dimension six. Every traceless factor has determinant $-1$, hence a nonzero image. The pullback commutator form is zero.

Taking all eight maps gives an additive code $C\subseteq(\mathbb F_2^2)^8$. It is isotropic for the sum of the eight qubit commutator forms. The [involution theorem](biased-parity.md) gives every nonidentity group element at least five traceless factors, so its codeword has at least five nonzero coordinates. This proves injectivity and minimum distance at least five.

## Counting two dual weights

Let $M=|C|$ and $(a,b,c,d)$ count codewords of weights $(5,6,7,8)$, so $M=1+a+b+c+d$. Weight parity is linear on $C$: on one qubit Pauli label $(x,z)$ the indicator of a nonzero label modulo two is $x+z+xz$, whose polar form is the symplectic form. It follows that $a+c\le M/2$.

For a word $w$ of weight $h$, summing the character $(-1)^{[u,w]}$ over all words $u$ of weight $j$ gives
$$
K_j(h)=[t^j]\,(1+3t)^{8-h}(1-t)^h.
$$
This follows site by site: at a nonzero site of $w$ the three nonzero $u$ labels contribute signs summing to $-1$. Character orthogonality shows that $M^{-1}\sum_{w\in C}K_j(\operatorname{wt}w)$ counts the weight-$j$ words in $C^\perp$. Weighting the sum by $(-1)^{\operatorname{wt}w}$ counts the weight-$j$ words in the coset whose symplectic character on $C$ is that parity character. This coset exists because every linear functional on $C$ extends to the ambient space with its nondegenerate symplectic form.

At weight one the two nonnegative counts give $24\pm4(a-c)-8d\ge0$. Thus $d\le3$ and $|a-c|\le6-2d$. At weight two the ordinary dual gives $252-8a-12b+28d\ge0$. Substituting for $b$ and combining,
$$
3M-66\le a+3c+10d=2(a+c)+(c-a)+10d\le M+6+8d\le M+30.
$$
Consequently $M\le48$. Since $M$ is a power of two, $M\le32$. [Lean verification of the counting inequalities](lean/SymmetryCount.lean).

## Boundary of this counting argument

An isotropic additive code of order 32 and minimum distance six exists. Label sites by $x\in\mathbb F_2^3$. Let $T$ be multiplication by a primitive element of $\mathbb F_8$ in a binary basis. Use the local labels $(a\cdot x+u,(Ta)\cdot x+v)$ for all $a\in\mathbb F_2^3$ and $u,v\in\mathbb F_2$. For $a\ne0$ the two linear forms are independent, giving exactly two zero sites. For $a=0$ the three nonzero constant words have weight eight. The symplectic inner product sums a polynomial of degree at most two over all three bits and vanishes modulo two. Thus the additive-code step allows rank five. Existence of an AME with that symmetry would require additional marginal identities.

## An exact construction problem at rank five

One can use the displayed code as a concrete symmetry choice for a positive search. Let its five independent commuting representatives act on the **qubit** factors in the local decomposition $6=2\times3$, and trivially on the trits. Fix a joint eigenspace $K$ of the five generators. It has dimension eight, by tracing their stabilizer projector. Paulis that commute with the code preserve $K$. Modulo the stabilizer they restrict to an orthogonal basis of 64 logical matrices on $K$: a non-stabilizer Pauli in the normalizer has trace zero on $K$ by expanding the projector, and the ambient nondegenerate symplectic form gives $2^{16-2\cdot5}=64$ cosets.

The [exact enumeration](five_check_code.py) finds minimum physical weights $0,3,4$ for respectively $1,28,35$ logical Pauli cosets. Thus every nonidentity logical Pauli has a representative on at most four sites. Its expectation in any AME supported in this eigenspace must vanish. The eight-qubit density matrix is therefore exactly $I_K/8$. Such a candidate must have the form
$$
\psi=8^{-1/2}\sum_{a=1}^8 |a\rangle V|a\rangle ,
$$
where $|a\rangle$ is an orthonormal basis of $K$ and $V:\mathbb C^8\to(\mathbb C^3)^{\otimes8}$ is an isometry. The two factors are regrouped sitewise into quhexes.

For each four-set $S$, enumerate the binary Paulis supported there and commuting with the stabilizer, and write $L$ for each restriction to $K$. There are eight distinct logical labels on each such set. The exact residual equations are
$$
\operatorname{Tr}(L^{\mathsf T} V^\dagger Q V)=0
$$
for every qutrit Weyl $Q$ supported in $S$ and every such $L$, omitting the joint identity. Transpose is in the chosen basis of $K$. All other binary Paulis supported in $S$ take $K$ to an orthogonal eigenspace and already have zero joint expectation. These equations are necessary and sufficient **within this specified eigenspace**, since the products of the binary and ternary Weyls span the four-quhex matrix algebra and the isometry provides normalization. The 14 four-sets giving abelian logical subgroups realize seven different subgroups twice each. An isometry meeting the full system is still missing.

The maximally mixed logical reference extends to **any** five independent symmetries acting as binary Paulis on the qubits and trivially on the trits. Their binary label code $C$ is isotropic of dimension five and minimum weight at least five. If a nontrivial normalizer coset $u+C$ had minimum weight at least five, adjoining $u$ would give an isotropic code of dimension six and the same distance bound. The counting argument above rules this out. Hence every nonidentity logical Pauli has a representative of weight at most four, and the qubit state is exactly $I_K/8$ for any such code. The extra pair-channel statements in the [isometry analysis](five-channels.md) use the particular code displayed here.

In that same bit–trit splitting, six independent pure-ternary Pauli stabilizers are impossible. They would put the rank-eight ternary projector in a dimension-nine stabilizer eigenspace. A low stabilizer in that eigenspace violates four-uniformity immediately; otherwise subtracting the rank-eight projector from the dimension-nine projector gives a pure AME(8,3), also impossible. [Hyperplane argument](five_glue.md).
