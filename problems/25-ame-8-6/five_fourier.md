# Logical-site two-copy relaxation

The rank-five binary symmetry singles out an eight-dimensional space \(K\). In this space, a putative AME state takes the form
\[
|\psi\rangle=\frac{1}{\sqrt8}\sum_{i=1}^{8}|i\rangle V|i\rangle,
\qquad V^\dagger V=I_K.
\]
Here the first subsystem is the three-qubit logical reference and \(V\) maps it into the eight qutrits.

For a logical Pauli \(L\) and a qutrit support \(T\), define \(a(L,T)\) as the mean of \(|\langle\psi|L\otimes Q|\psi\rangle|^2\) over the \(8^{|T|}\) qutrit Weyls \(Q\) with exact support \(T\). It is nonnegative and \(a(I,\varnothing)=1\). If a binary representative of \(L\) has support whose union with \(T\) lies on at most four sites, the AME marginal equations force \(a(L,T)=0\) except at the joint identity. The verifier enumerates those binary representatives and the site and logical-Pauli symmetries preserving them.

Average \((|\psi\rangle\langle\psi|)^{\otimes2}\) over identical logical Pauli conjugations and identical on-site qutrit unitary conjugations on the copies. Let \(\Omega\) denote the resulting operator and \(\Gamma\) the transpose on the second copy. Then
\[
\Omega^\Gamma=\frac1{8\cdot3^8}
\sum_{L,T}a(L,T)\,\Pi_L\otimes
\bigotimes_{i\notin T}\Phi_i\otimes\bigotimes_{i\in T}(I-\Phi_i).
\]
The logical Bell projector \(\Pi_L\) and the local maximally entangled projector \(\Phi_i\) have rank one. Before averaging, transposing the second copy gives the Bell-basis squared overlaps \(a/(8\cdot3^8)\). The qutrit unitaries act irreducibly on the complement of each local Bell vector, so the eigenvalues in each exact support sector are averaged.

Ordinary positivity follows by transposing this formula back. On logical Bell labels \(b\), the transpose of \(\Pi_L\) has eigenvalues \((-1)^{q(b+L)}/8\), with \(q(x,z)=x\cdot z\) over \(\mathbb F_2\). At each qutrit site, \(\Phi^\Gamma=F/3\), where \(F\) swaps copies. In the relative common scaling by three, the two local input coefficients are \(1,2\) on a symmetric output and \(-1,4\) on an antisymmetric output. Global swap symmetry requires all sectors where logical Bell swap parity plus the number of antisymmetric qutrit sites is odd to have zero eigenvalue. All even-output eigenvalues must be nonnegative.

The verifier also checks isometry constraints. For fixed \(L\), the Hilbert–Schmidt norm of \(VL^{\mathsf T}V^\dagger\) is \(\sqrt8\), giving the exact Parseval equation
\[
\sum_T8^{|T|}a(L,T)=\frac{3^8}{8}.
\]
For fixed \(Q\), the compressed operator \(V^\dagger QV\) has squared Hilbert–Schmidt norm at most eight. Expanding it in logical Paulis and averaging over support \(T\) gives \(\sum_L a(L,T)\le1\).

Run `python3 -B five_fourier.py` to regenerate the compressed rows and check the rational witness. The verifier checks the full 16,384 output sectors independently with a separable integer transform. The exact assignment establishes feasibility of this logical-site two-copy relaxation. It leaves the existence of a compatible pure state and the behavior of stronger extensions unresolved.
