# An obstruction for an eight-triple packing in a six-row ternary stabilizer

Let a ternary stabilizer on eight sites have six independent generators, and let its normalized code projector be four-uniform. The six rows in symplectic coordinates give one matrix $C_i$ of size $6$ by $2$ at each site. Write $U_i$ for its column span. Four-uniformity gives rank six on any four sites, since the kernel of restriction to those sites consists of stabilizers supported on the complementary four. For the same reason, rank four on a triple is equivalent to a five-site reduced projector of rank $3^{5-(6-4)}=27$ on its complement.

**Proposition.** The triples of rank four cannot include eight triples in which each pair of sites occurs at most once. The argument concerns the ternary stabilizer marginal of the proposed construction. It leaves unrestricted AME(8,6) open.

## Triple packing

A site belongs to at most three triples, since the other sites on those triples are distinct. Eight triples require total degree 24, so all eight sites have degree three. The four unused pairs form a perfect matching. The following representative labels sites A through H by the points $(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)$ of the ternary affine plane. The eight lines avoiding the origin are

$$
 CDE, FGH, ADG, BEH, ACH, BDF, BCG, AEF .
$$

For completeness, the [enumeration](five_trit_affine.py) fixes the unused matching to that of this example by relabeling. It chooses the least remaining covered pair, tries each third site whose two other edges remain, and recurses after deleting the three edges. This enumerates exactly eight packings for the fixed matching. Permuting the four matched pairs and interchanging their endpoints produces all eight from the displayed representative.

## Multilinear coordinates

For a marked line $L$ and a point $p$ off it, $U_p$ is a two-dimensional complement to the four-dimensional line span, by the four-site rank condition. Every point lies off some line. Any two point spaces are disjoint since a line through one omits the other. Every nonline triple spans six dimensions: it contains a covered pair (the uncovered pairs are a matching), and those two spaces already span their line. The remaining point lies off that line.

In particular $A,B,C$ give a direct sum of three two-dimensional blocks. Each block projection of $D$ is invertible since $D$ lies in a nonline triple with each choice of two frame sites. Choose coordinates so that $C_D=(I,I,I)^t$, written here as a vertical stack of blocks, while the three frame sites use their individual coordinate blocks. A block formula specifies just the plane, allowing an invertible change of its two columns. With this convention the remaining planes have stacks

$$
 E=(I,I,T),\qquad F=(I,S,I),\qquad G=(0,I,I),\qquad H=(I,0,T).
$$

Indeed $E$ belongs to $C+D$, and its first projection is injective by disjointness from $C$. Likewise $F$ belongs to $B+D$. Intersecting $A+D$ with $B+C$ gives $G$, and intersecting $A+C$ with $B+E$ gives $H$. Here sums denote spans of planes. The line $AEF$ gives $TS=I$ by comparing the second and third components of $F$ with those of $E$. The line $FGH$ gives $T=I-S$ by writing a vector of $H$ as a sum of vectors of $F$ and $G$. Therefore

$$
 T^2-T+I=(T+I)^2=0
$$

over the ternary field. The common change of basis in the three blocks that triangularizes $T$ also triangularizes $S=I-T$. Both have diagonal $(2,2)$. This includes the case of a nonzero nilpotent part.

## Symplectic form

Isotropy is $\sum_i s_i C_i J C_i^t=0$ with $J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$ and each $s_i$ nonzero. Indeed row operations act by congruence, and the local column changes used above multiply the alternating form by nonzero determinants. In the normalized stacks all blocks are upper triangular with identical diagonal entries within each block. Reading the three diagonal values at each site gives

$$
 (1,0,0), (0,1,0), (0,0,1), (1,1,1), (1,1,2), (1,2,1), (0,1,1), (1,0,2).
$$

Denote these triples by $v_i$. In block $(p,q)$ the lower-left entry of the symplectic sum is $-\sum_i s_i v_{ip}v_{iq}$, independently of the strictly upper triangular parts. Thus six scalar moments must vanish. Write the weights in site order as $(a,b,c,d,e,f,g,h)$. The three off-diagonal moments give $f=d+e$, $h=-d$, $g=-e$. The diagonal moments give $a=e-d$, $b=d-e$, $c=-d-e$. If both $d,e$ are nonzero, then either $e=d$ or $e=-d$, so either $a$ or $f$ vanishes. This contradicts invertibility of all eight local basis changes.

Run `python3 -B five_trit_affine.py` to reproduce the packing classification and the entire nine-vector moment kernel using integer arithmetic modulo three.
