# Two overlapping rank-27 marginals of the eight-trit seed

The rank-nine ternary stabilizer seed in [five_trit_seed.py](five_trit_seed.py) has two rank-27 marginals. Their masks 31 and 182 share sites 1, 2 and 4, numbering sites from zero. The following six-block relaxation admits an exact rational solution for the fixed seed.

For binary and ternary masks B and T, write p(B,T) for the proposed joint purity. The verifier imposes complement equality and every AME dimension identity on at most four sites. For each marked five-site mask U it imposes the [rank-equality relations](five-rank-equality.md) simultaneously. If T contains exactly one trit of U, removing that trit multiplies p(B,T) by three for arbitrary B and exterior trits. If T contains four trits of U, adjoining the fifth multiplies p(B,T) by three. These relations follow by applying the one-trit decoupling and the erasure identity to an arbitrary reference subsystem. Within U any four or fewer bits factor from any subset of its trits. The five-bit marginal is flat.

Further equations use the entire ternary code. Let S be its stabilizer modulo phases, and let H(T) be the logical Weyl labels in its normalizer that have a representative supported inside T. In a purification of the flat code state, compressing a ternary Weyl to the code gives zero if it fails to normalize S. Otherwise its compression agrees with its logical Weyl up to phase. Each label in H(T) has exactly as many representatives on T as the identity has, namely the number of stabilizers supported on T. The local Pauli expansion of purity therefore gives
$$
 p(B,T)=\frac{|S_T|}{3^{|T|}}\sum_{L\in H(T)} h_B(L),
$$
where $h_B(L)$ sums the squared correlations with binary Paulis supported in B, divided by the binary dimension. The empty-bit case fixes every ternary purity to the prefactor. Equality of the label sets H(T) for two masks equates their purities at each B after dividing out that prefactor. The verifier imposes those proportionalities across all 65,536 mask pairs.

The sector tests group the sites into six blocks with masks 6, 16, 1, 8, 160 and 64. They keep the bits and trits of each block as separate parties. A block containing two sites contributes a binary party of dimension four and a ternary party of dimension nine. On the 4,096 resulting mask pairs, [the verifier](five_rank_pair.py) checks all 12,288 swap, two-copy partial-transpose and Pauli support inequalities exactly from [332 rational parameters](five_rank_pair.txt). Complement symmetry forces each odd swap sector to vanish. Run `python3 -B five_rank_pair.py` in this folder.

Thus these simultaneous rank-27 conditions, all ternary-mask purities and the selected sector tests are consistent. The finer inequalities that split sites within either grouped pair and all higher-order state equations remain open.
