# Parity obstruction for conditional qubit stabilizer states

Identify each six-dimensional site with a qutrit and a qubit. Expand a normalized state as
$$
 |\Psi\rangle=\sum_{t\in\{0,1,2\}^8} c_t |t\rangle\otimes |s_t\rangle,
 \qquad p_t=|c_t|^2,
$$
with a normalized eight-qubit state for each nonzero branch. If every such state is a pure qubit stabilizer state and every $p_t$ is rational with odd denominator in lowest terms, then $\Psi$ cannot be AME(8,6). In particular this excludes a uniform superposition over any odd number of ternary strings with arbitrary phases and arbitrary pure stabilizer branches. The local identification can vary by site.

## Proof

For any four-site set $A$, tracing the qutrits from the AME marginal on $A$ would give a maximally mixed four-qubit state. Equivalently, for each nonidentity Hermitian Pauli string $P$ supported in $A$,
$$
 \sum_t p_t \langle s_t|P|s_t\rangle=0.
$$
Take one representative for each of the 35 unordered four-versus-four bipartitions. Multiply by a common odd denominator $D$ of the probabilities, sum the equations over all representative sets and their nonidentity strings, and reduce modulo two. A stabilizer expectation is $0$, $1$, or $-1$, with a nonzero value exactly when the Pauli occurs in the stabilizer up to sign. If $d_t(A)$ is the dimension of the stabilizer subgroup supported in $A$, the sum of these expectations for branch $t$ and cut $A$ thus contributes $2^{d_t(A)}-1$ modulo two.

Every pure qubit stabilizer state is equivalent to a graph state under single-qubit Clifford operations, which preserve all support counts. For the graph with binary symmetric adjacency matrix $G$, the unsigned stabilizer consists of the strings represented by $(x,Gx)$. Such a string is supported in $A$ precisely when $x_{\bar A}=0$ and $G_{\bar A,A}x_A=0$. Thus the cut contributes one modulo two exactly when the cross matrix is singular. [Van den Nest, Dehaene, and De Moor, section III](https://arxiv.org/abs/quant-ph/0308151).

The number of nonsingular cuts is even. Over $\mathbb F_2$, each cross determinant sums perfect matching indicators because the determinant signs disappear. Each perfect matching of the graph crosses exactly eight unordered four-versus-four cuts, by assigning one endpoint per edge to either side and identifying complementary assignments. Therefore the sum of the 35 cross determinants vanishes in $\mathbb F_2$, and each branch has an odd number of singular cuts.

The summed Pauli equations now give $0\equiv\sum_t Dp_t=D\equiv1\pmod 2$, a contradiction.

The same proof works for $2m$ sites with $m>1$ whenever $\frac12\binom{2m}{m}$ is odd. Each perfect matching crosses $2^{m-1}$ unordered cuts.

## Exact diagnostic

For an odd, uniform family of $M$ pure stabilizer branches, at least one Pauli on a representative cut has an odd signed sum and hence an expectation of magnitude at least $1/M$ in the corresponding four-qubit marginal. By Pauli orthogonality that marginal has purity at least $\frac1{16}(1+M^{-2})$. The theorem applies only under the stabilizer and probability hypotheses above.

## Block equations for testing other conditional states

For any balanced cut $A\mid B$, let $F_{u,v}$ be the $16\times16$ coefficient matrix of $c_{(u,v)}s_{(u,v)}$, with $u$ and $v$ the ternary strings on $A$ and $B$. Missing strings give zero blocks. The exact AME criterion is
$$
 \sum_v F_{u,v}F_{u',v}^{\dagger}=\frac{\delta_{u,u'}}{1296}I_{16}
$$
for every $u,u'$ and one orientation of each of the 35 cuts. The diagonal conditions require both $\sum_v p_{(u,v)}=1/81$ and a maximally mixed four-qubit marginal for the normalized mixture conditioned on $u$. The off-diagonal conditions test interference between different ternary rows. These conditions follow by flattening the full tensor and taking its Gram matrix, which also proves sufficiency.

## Reversing the roles of the bits and trits

There is a complementary obstruction for arbitrary bit-controlled changes of basis within a single qutrit stabilizer basis. Suppose the normalized conditional eight-qutrit states, labeled by the eight bits, are joint eigenstates of one fixed maximal qutrit Pauli stabilizer subgroup. Suppose all nonzero bit-string probabilities are rational with denominators coprime to three. This includes uniform weights on all 256 bit strings. The global six-level tensor cannot be AME.

First, no pure eight-qutrit state can have all four-site marginals maximally mixed. Indeed let $F_i$ swap the two copies of site $i$. The product $\prod_i(I-F_i)$ is positive semidefinite, since the factors are commuting positive operators. Its expectation on two copies would be
$$
\sum_{s=0}^8(-1)^s\binom8s 3^{-\min(s,8-s)}=-32/81.
$$
Here the swap on any subset has expectation equal to its purity, and purity agrees on complementary subsets of a pure state.

Consequently a joint stabilizer eigenstate has some nonidentity Pauli supported on at most four sites in its stabilizer, up to phase: its rank-one projector is the character-weighted group average, and tracing out sites kills every term acting nontrivially on them. Fix such a Pauli $P$, choosing its phase so $P^3=I$. All the branches are eigenstates of this same $P$. The global AME equations would require the convex combination of their eigenvalues to vanish, after tracing out the bits. The three eigenvalues are $1,\omega,\omega^2$; a convex combination vanishes exactly when the three total weights are each $1/3$. No sum of the assumed rational probabilities can have reduced denominator three. This argument allows arbitrary phases on the branches and all eight bits may control the choice of basis eigenvector.

## A multiplicity obstruction with arbitrary bit amplitudes

Fix a four-versus-four cut A,B. Suppose that for every occupied eight-bit string $(a,b)$ the ternary branch is an eigenvector of the same nonidentity ternary Pauli P supported in B, with eigenvalue $\omega^{f(a)+h(b)}$. The functions f and h on their respective four-bit strings may be arbitrary. This is impossible for an AME even when the bit probabilities are arbitrary real numbers.

Indeed let the left operator apply the phase $\omega^{f(a)}$ conditional on the bits of A, acting trivially on the trits. On B apply P and the bit-controlled scalar $\omega^{-h(b)}$. Their actions on the proposed state coincide term by term. On a maximally entangled balanced cut, left and right operators having this property have identical eigenvalue multiplicities: the invertible coefficient matrix intertwines one with the transpose of the other. Each left multiplicity is divisible by 81. The three right multiplicities are all $16\cdot27=432$, since a nonidentity ternary Pauli of order three has three equally large eigenspaces on four trits. This contradicts divisibility by 81.

For example, consider an arbitrary eight-qubit amplitude tensor, with each bit string selecting a translate of one fixed ternary stabilizer state. Allow arbitrary bit-dependent scalar phases. If the ternary Weyl translation label is a sum of eight vector-valued functions, one of each site's bit, this construction fails. The fixed stabilizer has a nonidentity P on some four sites by the swap argument above. Conjugation by the translated Weyl changes its eigenvalue by a character of the translation label, so its exponent separates across that cut. This excludes arbitrary reweighting of the bits in the eight-party counterpart of the mixed quadratic phase family used in [Kitamura's nine-site witness](https://github.com/KitaKen1/ame-9-6-lean). Nonseparable control of the stabilizer eigenvalues is a possible way around this obstruction.

## An odd-rank binary support with one arbitrary remaining ray

In any bit–trit splitting let the eight-bit marginal be flat on a subspace of odd dimension K. For an AME this subspace can contain at most K−2 members of **any one orthonormal qubit stabilizer basis** (the joint eigenbasis of a maximal commuting Pauli group). For K=1 the binary marginal would itself have to be a pure four-uniform eight-qubit state, which is impossible. In particular the nine-dimensional image of the [ternary-code encoding](trit_six.md) can contain at most seven vectors from any such basis. Its orientation relative to the logical input basis is unrestricted.

Indeed, if K−1 members belong to the support, complete them there by a unit vector v. For a nonidentity Hermitian Pauli Q on at most four sites, the sum of the first K−1 expectations is an even integer. For Paulis of the common group each contribution is a sign; outside that group they all vanish. Four-uniformity requires their sum plus the expectation in v to vanish. The latter lies in [−1,1], so both vanish. Thus every four-bit marginal of v is flat. With F the single-site swap on two copies, the expectation of the positive operator given by the product of all eight factors I−F would then equal the alternating sum of subsystem purities. Complementarity of v makes this sum
$$
 \sum_{j=0}^8(-1)^j {8\choose j}2^{-\min(j,8-j)}=-13/8,
$$
a contradiction.

The same reasoning gives a cutwise stability estimate. Write b for the flat rank-K mixture and v for the remaining pure vector. For each Pauli Q the absolute value after adding an even integer to its expectation in v is at least the original absolute value. Expanding a four-qubit purity in Pauli coefficients yields, on every four-set A,
$$
 16\operatorname{Tr}(b_A^2)-1\ \ge\ K^{-2}\big(16\operatorname{Tr}(v_A^2)-1\big).
$$
This exclusion includes coherent superpositions for the remaining ray and does not require the original ternary measurement branches to be stabilizer states.

### Unequal Schmidt weights and a finite gap

Suppose the binary sector of an AME has odd rank $K\ge3$. In a Schmidt basis let the first $K-1$ binary vectors be members of one stabilizer basis, let the remaining unit vector be $v$, and write $p_1,\ldots,p_K$ for their squared Schmidt coefficients. Then
$$
 \sum_{j<K}|p_j-p_K|\ \ge\ p_K\sqrt{13/525}.
$$
Thus varying only the probabilities requires a finite departure from equal weights. This condition allows unrestricted complex amplitudes in $v$.

To see this, put $e=\sum_{j<K}|p_j-p_K|$. For a nonidentity Pauli $Q$ on at most four sites, the unweighted sum of the first $K-1$ expectations is an even integer $m$. Replacing each $p_j$ by $p_K$ in the zero-expectation equation costs at most $e$. Therefore $p_K|m+\langle Q\rangle_v|\le e$, which implies $|\langle Q\rangle_v|\le e/p_K$ because $|\langle Q\rangle_v|\le1$. Outside the common unsigned stabilizer group the expectation in $v$ vanishes exactly. On any four-set the group has at most 15 nonidentity members, since a commuting independent family on four qubits has at most four generators. Consequently $16\operatorname{Tr}v_A^2-1\le15(e/p_K)^2$ on each four-set.

For a pure eight-qubit vector write $a_j$ for the sum of squared expectations of Pauli strings of weight $j$. Expanding the positive swap product above on two copies and pairing complementary purities gives
$$
 0\le-26-9a_1-a_2+a_3+a_4.
$$
Indeed the coefficient of $a_j$ before scaling by 16 is the sum over $s=j,\ldots,4$ of $(-1)^s2^{-s}\binom{8-j}{s-j}$ with multiplicity two for $s<4$ and one otherwise. Thus $a_3+a_4\ge26$. The sum over the 70 four-sets of $16\operatorname{Tr}v_A^2-1$ is $35a_1+15a_2+5a_3+a_4\ge26$. Combining both estimates proves the stated gap. The equal-weight cutwise inequality above likewise forces a binary four-site purity excess of at least $13/(560K^2)$ on at least one cut.
