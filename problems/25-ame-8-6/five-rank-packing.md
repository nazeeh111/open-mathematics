# How often can five-trit marginals have small rank?

Fix a common identification of each party with a qubit and a qutrit. Of the 56 five-trit reductions of a hypothetical AME(8,6), **at least 48 have rank at least 30**. If a five-set has the minimum rank 27, each of its 15 neighbors obtained by exchanging one site has rank at least 39 and divisible by three. These statements apply to arbitrary complex states satisfying the AME equations.

## Two overlapping five-sets

Let the sets be $Ci,Cj$ with four common sites $C$ and $i\ne j$. Write $r$ for the six-trit density matrix on their union and $p_i,p_j$ for the two five-trit purities. Define $A=27r_{Ci}\otimes I_j$ and $B=27r_{Cj}\otimes I_i$, ordering the factors consistently. These operators are positive contractions. Indeed a positive operator on a trit and another system obeys $D\preceq 3I\otimes\operatorname{Tr}_{\rm trit}D$ by the Schmidt decomposition and Cauchy–Schwarz on each pure term. Here $r_C=I_{81}/81$. Contracting the two outside indices gives
$$
 \operatorname{Tr}(AB)=27^2\operatorname{Tr}(r_C^2)=9,
 \qquad \operatorname{Tr}(r(A+B))=27(p_i+p_j).
$$

For positive contractions on the same space,
$$
 \|(A+B-I)_+\|_2^2\le\operatorname{Tr}(AB)
$$
where $\|\cdot\|_2$ denotes Hilbert–Schmidt norm. To prove this, dilate $A$ to the projection with diagonal blocks $A,I-A$ and off-diagonal blocks $\sqrt{A(I-A)}$ on the original space and an auxiliary copy. Dilate $B$ by the same formula using a *different* auxiliary copy, extending both projections by zero on the unused copy. The lifted projections $P,Q$ satisfy $\operatorname{Tr}(PQ)=\operatorname{Tr}(AB)$. For projections the squared norm in the inequality is exactly $\operatorname{Tr}(PQ)$. On a principal-angle block the eigenvalues of $P+Q-I$ are $\pm\cos\theta$ and the product trace is $\cos^2\theta$. The common range contributes one per dimension and all other one-dimensional blocks contribute zero. The min–max principle bounds the positive eigenvalues of the original compression by those of the dilation.

It follows by Hilbert–Schmidt Cauchy–Schwarz and the [six-trit purity bound](six_sector.md) that
$$
 27(p_i+p_j)\le 1+\sqrt{9\operatorname{Tr}(r^2)}
              \le 1+\sqrt{7/10}.
$$
For rank at most 29 the purity is at least $1/29$. Two such sets would give $54/29>1+\sqrt{7/10}$, since $10\cdot25^2>7\cdot29^2$. Thus any two exceptional five-sets have at most three points in common. Their complementary triples share at most one point. At each vertex, the triples through it use disjoint pairs of the seven remaining vertices, so its degree is at most three. Counting incidences gives at most $8\cdot3/3=8$ triples. The eight triples in the [finite check](five_rank_packing.py) meet this combinatorial limit. Realizability by marginal ranks imposes additional conditions.

## The rank-27 case

If $r_{Ci}$ has rank 27, its support exactly corrects the erasure of trit $i$. More precisely the [decoder identity](five-rank-equality.md) holds with any reference. Apply it to the six-trit state, treating $j$ as reference. Isometric encoding preserves the nonzero spectrum. After tracing out $i$, the state on $Cj$ is unitarily equivalent to the decoded six-trit state tensored with $I_3/3$. Its rank is therefore three times the rank of $r$, and its purity is $\operatorname{Tr}(r^2)/3$. The rank bound 13 gives the asserted 39. For each of the three choices of added trit $j$, the five neighbors obtained by choosing the removed trit from the original five-set have identical nonzero spectra.

A [rank-nine ternary code](five-trit-seed.md) tests rank 27 constructively. Compatibility with the eight qubits is a separate requirement.

## Repairing a product of a binary and a ternary tensor

Start with any pure eight-bit state times any pure eight-trit state. Apply an arbitrary linear map acting on selected elementary legs, allowing postselection with a nonzero output. At least four binary legs and three ternary legs must be touched to obtain an AME. If five bits are untouched, the initial Schmidt support there has dimension at most eight, and the map cannot enlarge it. In a solution the five-bit rank is at least 16 by [spin flip on five qubits](marginal-compatibility.md#one-bit-of-correlation-in-every-five-site-marginal-at-d6). Similarly six untouched trits would have support of dimension at most nine, whereas a solution requires at least 13. With exactly three touched trits, the five untouched trits have rank at most 27 initially and must attain 27. The flat five-bit spectrum and the adjacent-rank constraints above then apply. These restrictions permit arbitrary gates on the selected legs and arbitrary entanglement within either input tensor.
