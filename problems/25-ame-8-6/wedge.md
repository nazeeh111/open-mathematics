# Projecting two ququarts onto one six-level party

Identify each four-level constituent with two qubits. At each of the eight parties project the pair of constituents onto $\bigwedge^2\mathbb C^4$, of dimension six. **No pure stabilizer state on the 32 virtual qubits can give AME(8,6) by this projection**, even when the two layers start entangled with one another. The output may use any local unitary identification of the wedge with $\mathbb C^6$.

Use a Bell basis labeled by two-qubit Weyl matrices $X^x Z^z$ for $x,z\in\mathbb F_2^2$. Transposing such a matrix gives the same matrix times $(-1)^{x\cdot z}$; interchanging the two constituents transposes the coefficient matrix. Thus the retained Bell labels at each site are precisely
$$
\Omega=\{(x,z)\in\mathbb F_2^4:x\cdot z=1\}.
$$
For a nonzero binary character $\chi$ on these four coordinates, $\sum_{s\in\Omega}\chi(s)=\pm2$. For example insert $\mathbf1_\Omega=(1-(-1)^{x\cdot z})/2$ and sum over $z$ first. The trivial character sums to six. Therefore each nontrivial local character restricted to $\Omega$ has eigenspace dimensions two and four.

The virtual Bell basis is a Clifford basis (two ordinary qubit Bell transforms per site, with a permutation of qubits). A stabilizer state in this basis has support on an affine binary subspace. On full support its amplitudes are proportional to $i^{\ell(s)}(-1)^{q(s)}$ with an integer linear function of the binary bits and a binary quadratic function. These standard stabilizer facts follow, for example, from [Dehaene and De Moor, Theorem 5](https://arxiv.org/abs/quant-ph/0304125).

* **Proper affine support.** Some nonzero binary character is constant on the parent support and hence on every surviving output word. Its nontrivial local factors have minority rank two and its other factors are scalar. A nonzero projected state therefore has a product symmetry excluded by the [biased parity theorem](biased-parity.md). This branch remains excluded after arbitrary invertible output filters. Before filtering, the parity probability bound further gives squared overlap at most $80/81$ between any normalized state in that parity class and any AME.
* **Full support.** Projection restricts the flat phase table to $\Omega^8$. In any four-versus-four flattening compare distinct rows. Terms involving only row coordinates give a fixed unit phase, and terms involving only column coordinates cancel in the phase ratio. The quadratic cross terms contribute a binary character in each of the four column labels. Thus the row overlap is proportional to a product of four sums from $\{6,2,-2\}$. It cannot vanish. In fact if $\rho$ is the normalized marginal, every off-diagonal entry has magnitude at least $1/(1296\cdot81)$, so $1296\operatorname{Tr}(\rho^2)-1\ge1295/6561$ on each cut.

These proofs cover the specified stabilizer-parent projection. General nonstabilizer parents and general changes of the virtual embedding can give other phase structures.
