# An exact six-level tensor with 28 perfect balanced cuts

Use local labels $(b_i,t_i)\in\mathbb F_2\times\mathbb F_3$, for $i=0,\ldots,7$. With the binary and ternary edge weights in [candidate.py](candidate.py), define
$$
 \Psi(b,t)=6^{-4}(-1)^{\sum_{i<j}B_{ij}b_ib_j}
 \exp\left(\frac{2\pi i}{3}\sum_{i<j}T_{ij}t_it_j+i\pi\sqrt2\,t_0 b_1\right).
$$
This is a unit vector with all entries nonzero. The last phase couples the qubit and qutrit factors. For $t_0=1$, the normalized qubit fibre has a non-root-of-unity ratio between the amplitudes for the zero bit string and the string with only bit 1 set. In a computational-basis expansion of a qubit stabilizer state all nonzero relative phases are fourth roots of unity. [Dehaene and De Moor, Theorem 5](https://arxiv.org/abs/quant-ph/0304125).

## Certificate

For an uncoupled graph factor over $\mathbb F_p$, strip the diagonal phases from edges internal to either side. The reshaped matrix is then proportional to the character matrix of the cross bilinear form. This matrix has rank $p^r$, where $r$ is the cross-adjacency rank, and all nonzero singular values are equal. The verifier computes these cross ranks in finite-field arithmetic.

| Binary rank | Ternary rank | Unordered cuts | Uncoupled Schmidt rank |
|---:|---:|---:|---:|
| 4 | 4 | 28 | 1296 |
| 3 | 4 | 4 | 648 |
| 2 | 2 | 3 | 36 |

When the extra gate lies within a side it preserves the singular values. If the gate crosses, take the ternary control to be on the row side. When the ternary rank is four, different ternary row labels have orthogonal ternary column characters. The coupling applies a column-diagonal unitary to each binary block after arranging the ternary character basis. The singular values therefore agree with the uncoupled ones on all 32 such cuts. For the other three cuts the sum of the two controlled branches, indexed by $b_1$, has matrix rank at most twice the uncoupled rank. This excludes a perfect cut because $72<1296$.

The binary factor is the published graph $T_4$. Zhang, Ning, Shi and Zhang prove an upper bound of 56 perfect oriented four-site reductions for any pure eight-qubit state, or 28 unordered cuts. The example above makes no optimality claim for six-level tensors. [Extremal Maximal Entanglement, sections IV–V](https://arxiv.org/html/2411.12208v1).

## Repair by a phase controlled by one ternary coordinate

An arbitrary phase $\exp(i f(t_i,b))$ on this graph pair, with a single fixed ternary coordinate and any dependence on all eight bits, cannot improve the count beyond 28. Orient each cut with $i$ on the row side $A$. On ternary-rank-four cuts, summing over the ternary column indices kills overlaps between different ternary rows. Within a fixed ternary row, orthogonality requires the corresponding conditional qubit state to be perfect on the cut. Every perfect cut must therefore be perfect for each of the three conditional qubit states, which have at most 28 perfect cuts apiece by the qubit bound.

On a ternary-rank-two cut the ternary cross-form kernel has dimension two. It contains a nonzero vector with $i$-coordinate zero. Two rows with the same bit label whose ternary labels differ by this vector have equal cross characters, and the phase coupling depends on the same value of $t_i$ for both rows. They stay proportional, so this cut cannot be repaired within the phase family.

The same result holds for an arbitrary complex multiplicative reweighting $g(t_i,b)$, followed by normalization when the resulting state is nonzero. A perfect cut of ternary rank four requires each conditional qubit vector to be nonzero and to become perfect on that cut after normalization. For ternary rank two the two rows described above stay proportional, including when both vanish.

More generally, consider a multiplicative reweighting depending on all bits and on a fixed subset of ternary coordinates. The three ternary-rank-two cuts split the four matching pairs between the two $K_4$ layers into two pairs versus two pairs. The ternary cross matrices therefore split into two nonzero rank-one $2\times2$ blocks, one per layer. If both sites in either row-side block are unselected, a kernel displacement supported on those two sites leaves all selected coordinates unchanged and produces proportional rows after reweighting. The same conclusion holds for columns if both sites in a column-side block are unselected. Every pair of sites within either $K_4$ layer appears as a side's block in one of the three cuts. Thus a reweighting that repairs all three must select at least three ternary coordinates in each layer, for at least six in total.

## Variant with lower mean purity before coupling

Substituting the verifier's second ternary weight array yields another 28-cut graph pair. The uncoupled rank profiles $(r_2,r_3)$ across the 35 cuts are $(4,4)$ with multiplicity 28, $(3,4)$ with multiplicity three, $(2,4)$ with multiplicity two, and $(3,2)$ and $(2,2)$ with multiplicity one each. Taking the reciprocal of each Schmidt rank and averaging gives mean purity $96/(35\cdot1296)$ before coupling, compared with $144/(35\cdot1296)$ for the first uncoupled pair. The same mixed gate gives a coupled variant with exactly 28 perfect cuts. The full ternary cuts preserve their singular values, and on the other cuts the rank bound is at most $144$.

Dahbi had already attained 56 oriented perfect cuts for binary–ternary product tensors and proved optimality within that family. The count here serves as a benchmark for the coupled tensors. [Exact entanglement trade-offs, Proposition 4](https://arxiv.org/html/2605.05167v3).
