# Transfer equations for a ring of four perfect tensors

Place a four-leg perfect tensor at each vertex of a four-cycle. Each vertex has two external \(d\)-level legs and two internal bonds of dimension \(d\). Scale the local tensors so their balanced flattenings are unitary.

## Balanced cuts and graph bottlenecks

For the 24 cuts retaining both legs of one vertex, neither leg of a second vertex, and one leg of each remaining vertex, direct the internal paths from the absent vertex to the intact vertex. The local gates form an acyclic unitary circuit, so the global balanced flattening is unitary. The single alternating two-intact cut also has an acyclic unitary orientation.

The two adjacent two-intact cuts each have only two crossing bonds. The rank is exactly \(d^2\), and the nonzero Schmidt coefficients of the normalized state are all \(1/d\). To see equality, contract the two vertices on each side into a map from its two outward bonds to its four external legs. Flatten each local tensor from its bonds to its physical legs and use unitarity to compute the two-vertex Gram matrix. It is \(dI\) on the \(d^2\)-dimensional boundary, accounting for the sum over the internal bond on that side. The bottleneck persists for every choice of local perfect tensors.

The remaining eight cuts split every vertex. The internal bonds must then be directed around a cycle. Their unitarity is a separate condition.

## All-split transfer condition

For a fixed all-split orientation, let \(x_i\) denote the retained external index and \(y_i\) the other one at vertex \(i\), with adjacent bond indices \(l,r\). Define the transfer matrix
\[
M_i^{xx'}{}_{(l,l'),(r,r')}
  =\sum_y A_i(x,y;l,r)\,\overline{A_i(x',y;l',r')}.
\]
The two crossed local unitary identities give
\[
M_i^{xx'}(I)=\delta_{xx'}I,\qquad
(M_i^{xx'})^\dagger(I)=\delta_{xx'}I.
\]
Thus the scalar and traceless operator spaces decouple. Write \(T_i^{xx'}\) for the restriction to the traceless space. For the global flattening \(U\), contraction around the ring gives
\[
(UU^\dagger)_{\boldsymbol x,\boldsymbol x'}
=\delta_{\boldsymbol x,\boldsymbol x'}
 +\operatorname{Tr}\!\left(T_1^{x_1x'_1}T_2^{x_2x'_2}T_3^{x_3x'_3}T_4^{x_4x'_4}\right).
\]
Consequently each all-split cut is unitary exactly when the indicated loop trace vanishes on every index choice.

Both unitary identifications also yield the completeness identities
\[
\sum_{x,x'}(T_i^{xx'})^\dagger T_i^{xx'}
=\sum_{x,x'}T_i^{xx'}(T_i^{xx'})^\dagger
=dI_{\rm traceless}.
\]
For example, write \(U_i\) as the unitary from \(y,r\) to \(x,l\). For fixed traceless \(Q\) on \(r\), the \((x,x')\) blocks of \(U_i(I_y\otimes Q)U_i^\dagger\) are \(T_i^{xx'}Q\). Its squared Hilbert–Schmidt norm is \(d\|Q\|_F^2\). Interchanging the roles of \(l\) and \(r\) gives the other identity.

### Obstruction for adjacent conjugate-reversed pairs

Suppose the local tensors occur in adjacent pairs \((A,\widetilde A)\), \((B,\widetilde B)\), where \(\widetilde A(x,y;l,r)=\overline{A(x,y;r,l)}\), and similarly for \(B\). Consider an all-split orientation with matched choices of retained physical endpoints within each conjugate pair. For global Gram entries with matching indices \((x,x')\) on the first pair and \((z,z')\) on the second, the loop term equals
\[
\operatorname{Tr}\big(T_A^{xx'}(T_A^{xx'})^\dagger
                     T_B^{zz'}(T_B^{zz'})^\dagger\big)\ge0.
\]
Its sum over the \(d^4\) matching Gram entries is \(d^2(d^2-1)\) by the completeness identities. Cauchy–Schwarz gives \(\|UU^\dagger-I\|_F^2\ge(d^2-1)^2\). The unnormalized ring tensor has squared norm \(d^4\), as follows by summing both physical legs at each vertex and identifying the bond labels. For the normalized reduction \(\rho\), the excess therefore satisfies
\[
d^4\operatorname{Tr}(\rho^2)-1\ge(1-1/d^2)^2.
\]
At \(d=6\) this is \(1225/1296\). The obstruction applies independently to the two complementary pairs of matched all-split orientations in this restricted family.

### Positive control over larger fields

Let \(d\) be an odd prime power of at least five. Use local permutation tensors on field labels with two physical outputs given by two linear forms in adjacent bond variables. Take the ratios of the first to second coefficient to be \(\{1,-1\}\) at three vertices and \(\{c,-c\}\) at the fourth, where \(c\ne0,1,-1\). Use one as the second coefficient of each form. The local forms have distinct ratios and nonzero coefficients, so these are perfect tensors. Every all-split selection gives a cyclic linear map on the four bond variables whose determinant is nonzero because the product of its ratios is \(\pm c\ne1\). The complementary map is also invertible. This realizes all 33 graph-admissible cuts in those dimensions. Over the field of size three the two ratios must be \(1,-1\) at each vertex. Exactly four of the eight all-split cuts are then invertible, giving 29 perfect cuts for the linear-permutation ring.

## Graph and two-copy checks

Run `python3 -B ring_transfer.py` to enumerate alternate wirings and check the finite-field construction at five. Among connected loop-free four-vertex wirings, counting parallel bonds, the ring has the most acyclic cuts and the fewest bottlenecks. A triangle with one tail has 18 acyclic cuts and five bottlenecks. A wiring with one doubled edge has nine acyclic cuts and eight bottlenecks. Among the 18 connected simple six-vertex wirings with eight bonds and degree at most four, five have no bottleneck and the largest acyclic count is nine.

The script also checks the exact swap and partial-transpose spectra of the purity data that would result from a quhex ring with all eight all-split cuts perfect. These data have purity \(d^{-2}\) on the four adjacent-intact subsets and \(d^{-\min(|S|,8-|S|)}\) on all others. At \(d=6\) both spectra satisfy positivity. This leaves the unrestricted all-split transfer equations for quhex perfect tensors unresolved.
