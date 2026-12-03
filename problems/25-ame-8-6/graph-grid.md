# Simultaneous graph-basis saturation on three cuts

Use the binary and ternary graph matrices \(B,T\) of [the six-level graph tensor](candidate.md), with each site split into a qubit and a qutrit. The graph-basis vector with labels \(b,t\) is the normalized product graph state acted on by the onsite phase operators \(Z_2^b\) and \(Z_3^t\).

## Six syndrome grids

On a cut \(A\mid C\), strip the two internal graph phases by diagonal unitaries on the respective sides. For either prime \(p\), the remaining graph flattening is the matrix of characters of the cross form \(\Gamma_{AC}\). Let \(r\) be its rank. Its nonzero singular values are all \(p^{-r/2}\) after normalization, with \(p^r\) of them. On side \(A\), its range is the common \(+1\) character space of the translations by vectors in \(\ker\Gamma_{CA}\). An onsite phase label changes those characters to the corresponding dot products with the label. The same description applies to side \(C\). Distinct syndrome labels on a side therefore give orthogonal Schmidt subspaces there.

There are three balanced cuts on which both graph cross ranks equal two. A product graph-basis vector has Schmidt rank \(2^2 3^2=36\) there, and each side has 36 possible syndromes. If 36 graph-basis vectors have distinct syndromes on both sides, their flattenings act between disjoint pairs of 36-dimensional Schmidt subspaces. An equal-magnitude sum fills every block, with all \(1296\) singular values equal to \(1/36\). Every unit-modulus choice of coefficient phases gives the same result when the vector sum is scaled by \(1/6\).

For an explicit simultaneous choice, use binary labels \(Mv\) and ternary labels \(Nw\), where \(v\in\mathbb F_2^2\) and \(w\in\mathbb F_3^2\). In site order, the rows of \(M\) are
\[
 (00,01,10,11,00,11,01,10),
\]
and the rows of \(N\) are
\[
 (00,01,12,11,11,20,00,21).
\]
On each of the six sides, the two kernel generators in each prime can be chosen one per four-site layer. In the binary case their syndromes are given by two distinct nonzero row differences. The second is the image of the first under an order-three linear transformation. The verifier checks all six binary and ternary maps for bijectivity.

A non-Cartesian variant flips bit-site zero of all four labels \(Mv\) on the \(w=0\) slice. At each fixed \(w\), a binary label translation permutes the four binary syndromes on every side. The ternary map still distinguishes the nine slices, so all six bijections survive. The variant uses eight distinct binary labels.

## Obstruction for a fixed binary plane

Consider grids with nine distinct ternary labels and four binary labels on each ternary slice. Suppose each slice is a coset of the same binary two-dimensional plane \(U\), and \(U\) gives a binary bijection on all six sides. The verifier exhausts the 10,795 binary two-planes, from which exactly 32 pass those six tests. For every passing plane there are two nontrivial binary graph stabilizers of weight four whose characters are trivial on \(U\), with complementary supports.

Each graph-basis vector is an eigenvector of such a stabilizer. Its eigenvalue is constant over the four binary labels in one slice and equals \(+1\) or \(-1\). For an equal-magnitude superposition its expectation is therefore an average of nine signs, which cannot vanish. Coefficient phases cancel because the stabilizer is diagonal in the graph basis. The stabilizer is supported on a four-site side, so the corresponding balanced cut cannot be perfect. This excludes this fixed-plane family from AME and leaves grids with varying binary planes outside the argument.

Run **python3 -B graph_grid.py** to verify both sets of six bijections and the complete binary-plane enumeration. [Verifier](graph_grid.py).
