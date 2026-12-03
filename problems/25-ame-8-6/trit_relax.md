# Two-copy test averaged over the eight bit sites

Consider the pure state on two reference qutrits and eight output qubits in the [rank-six isometry construction](trit_six.md). There is an exact feasible assignment for the averaged purity, support-positivity, ordinary swap, and partial-transpose tests below. The assignment even sets all reference correlations on up to two qubits to zero.

For each logical Weyl L, let b(L,k) average, over k-site sets S, the sum of squared absolute expectations of L times every qubit Pauli supported inside S. Möbius inversion gives the mean for Paulis supported *exactly* on S as
$$
a(L,k)=\sum_{j=0}^k(-1)^{k-j}{k\choose j}b(L,j).
$$
All these numbers must be nonnegative. If L times every exact k-support is forbidden by the cut equations then the corresponding mean must vanish, except for the identity. A positive mean is consistent with these averaged zeros if it can be distributed among at least one allowed support. Testing the individual masks after reconstructing their complementary purities is stronger than this relaxation.

Set b(I,k)=u(k) and b(L,k)=v(k) for every nonidentity L. The assignment starts with u(k)=1 through k=4, v(0)=v(1)=v(2)=0, v(3)=1/64, and v(4)=1/10. At k above four use
$$
u(k)=\frac{2^{2k-8}}9[u(8-k)+80v(8-k)],\qquad
v(k)=\frac{2^{2k-8}}9[u(8-k)-v(8-k)].
$$
The mean purity on j reference qutrits and k qubits is then
$$
p(j,k)=\frac{u(k)+(9^j-1)v(k)}{3^j 2^k}.
$$
This follows by the orthogonal Weyl and Pauli expansions of a reduced density matrix. The assignment gives complementary purities p(j,k)=p(2-j,8-k). In particular the mean purities of zero through eight qubit sites alone are
$$
1,\ 1/2,\ 1/4,\ 1/8,\ 1/16,\ 1/32,\ 1/36,\ 1/18,\ 1/9.
$$

Ordinary swap sectors are the expectations of products of local symmetric or antisymmetric projectors on two copies. Normalizing each local projector by a positive constant does not affect its sign. For the corresponding expressions in p, each site's coefficients for no swap and swap are (1,1) or (1,−1). For the partial-transpose test, average the product of two identical pure-state projectors over local unitary basis changes acting equally on the two copies. This operator stays separable across copies, so its transpose on the second copy is positive. The partially transposed twirl has two eigenvalues per site, on the maximally entangled line and its orthogonal complement. Up to positive scale their respective coefficient rows are (0,d²−1) and (d,−1) in local dimension d. Taking tensor products and averaging the same number of selected bit sites gives the listed inequalities. Odd total antisymmetric parity has zero weight for a pure state.

Run `python3 -B trit_relax.py`. Exact rational arithmetic checks all 54 swap and partial-transpose inequalities, including the required zeros, and all 81 logical labels against the enumerated forbidden-support conditions at each weight. This witness assigns moments. Existence of an isometry realizing them or any other feasible moments remains open.

In fact this particular assignment cannot come from a physical isometry. If every pair of output qubits decoupled from the logical reference, the nine-dimensional image of V would detect every Pauli error of weight at most two, hence give an eight-qubit code of dimension nine and distance at least three. An exact semidefinite certificate puts the maximum dimension at eight. Thus every physical candidate in this rank-six construction must leak logical information on at least one output pair, even though the averaged two-copy test permits all pairs to decouple. [Anglès Munné and Huber, Table 1 and §4.2(a)](https://arxiv.org/html/2603.19901v1#S4.SS2)
