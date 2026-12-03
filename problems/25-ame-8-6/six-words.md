# A pure six-quhex code of dimension 27 and distance three

The six-site compatibility test needs code dimension 36. The following smaller code achieves 27. Each of its basis words is a product of a binary and a ternary graph-basis state across the bit–trit split. The labels of the two factors are coupled.

## Explicit states

For p=2,3 and a symmetric zero-diagonal six-vertex matrix G over the field of order p, define
$$
 |G;x\rangle=p^{-3}\sum_{y\in\mathbb F_p^6}
 \exp\!\left(2\pi i(\textstyle\sum_{i<j}G_{ij}y_i y_j+x\cdot y)/p\right)|y\rangle .
$$
Each wavefunction is normalized, and the p-character sum gives orthogonality for distinct x. The six physical sites are formed by regrouping corresponding bit and trit coordinates.

For the binary graph set the edge indicators in lexicographic order of the 15 unordered site pairs to the little-endian bits of 28838. For the ternary graph use the ordinary six-cycle. A label integer encodes its six little-endian field digits. Use the following nine binary and ternary seed label pairs:
$$
(45,704), (13,99), (43,612), (3,649), (22,469), (62,81), (29,335), (48,28), (34,450).
$$
For each pair retain its binary label and translate its ternary label by all three multiples of the digit vector for 366, adding digits modulo three. The span of the resulting 27 vectors is the code.

A Weyl error with shift s and phase t carries the graph label x to $x+t-Gs$, up to a scalar phase. For each of the 15 pairs of physical sites the [exact verifier](six_words.py) enumerates these displacement images separately in the two fields. They have cardinalities 16 and 81. Hence each nonidentity pair error has a nonzero displacement and zero diagonal expectation. The verifier checks that the difference between every two selected words lies outside the product image for every pair. All off-diagonal error matrix elements vanish as well. These facts prove the pure Knill–Laflamme identities for all operators on any two sites. The quantum Singleton bound rules out distance four at this dimension. The code has no nonidentity physical Pauli acting as a scalar on the whole code space, modulo global phases. A Pauli fixing each displayed graph word must induce zero displacement; its eigenphase depends on the word by a binary character times a ternary character. The two characters must separately be constant because their orders are coprime. The verifier checks all six-coordinate characters in each field and finds only the trivial ones.

Hu et al. construct a six-party dimension-$2p^2$ code by taking a binary dimension-two code times an odd-dimensional MDS code. At p=3 this gives dimension 18. The pure dimension-two binary code for these parameters is ruled out by a published exact bound. The present construction has a different, coupled label set. No global optimality or priority claim is made here. [Hu et al., §VI](https://arxiv.org/abs/0801.0831) · [Anglès Munné and Huber, equation (40)](https://arxiv.org/html/2603.19901v1#S4.SS2)

Purify the normalized code projector by choosing any 27-dimensional isometric embedding of its reference into two additional six-level sites. The two reference sites jointly with any two old sites then have flat spectrum of rank $27\cdot36=972$ by error detection. Complementarity gives that same spectrum for every one of the fifteen reductions onto four old sites. The target rank is 1296. The construction therefore yields only a partial eight-party tensor.

## Extension and repair tests

For each physical pair, the 1296 error displacements partition the complete graph dictionary into 36 cosets. A fresh dictionary word conflicts with an old word precisely when their pair projections name the same coset for at least one physical pair. The [finite check](six_words_repair.py) examines all 46,656 graph-basis words. Among unused words, none conflicts with fewer than three of the original words, and exactly 36 conflict with three. In particular the two-site error images of the entire code span the full Hilbert space. No additional vector of any form can extend this particular code with distance three.

Even if three original words are removed, a larger pure code cannot retain the other 24. For a removal triple the only permissible added directions are in the span of its three words and the unused graph words having no conflicts with any retained word, by orthogonality to every pair error on the retained vectors. Among the 2925 triples, 33 release one unused word and one releases three. All other triples leave a three-dimensional space. In each exceptional case the enlarged support lies inside just three cosets for at least one physical pair. Its entire orbit under that pair's error basis stays in dimension $3\cdot1296$. A pure replacement subspace of dimension k needs $1296k$ orthogonal error images there. Consequently it has dimension at most three, even allowing arbitrary complex replacement vectors.

The [search](six_words_search.py) restricts to three-word ternary-line orbits with constant binary label. Two orbits are compatible when every pair of sites gives disjoint images in the product quotient. Equivalently their binary class and ternary affine line do not coincide on any pair. The script searches the resulting graph and reproduces dimension 27 with alternative representatives. The certificate above is fixed independently of this search. The [parity obstruction](six_cws.md) rules out any size above 34 in the common binary stabilizer-basis class. It also bounds these three-word-orbit constructions by 30: for eleven orbits, each binary pair quotient has counts at most three and therefore counts $3,3,3,2$. Adding the virtual binary label given by summing the eleven labels fills each deficient class. This would give an odd total of three on every quotient class, excluded by the same parity proof.

Run from this directory:
```sh
python3 -B six_words.py
python3 -B six_words_repair.py
python3 -B six_words_search.py
```

[Lean 4 verification](lean/SixWords.lean) checks both graph encodings, all pair-error image dimensions and all 27 distinct combined quotient labels for every erased pair. The finite theorem has no axioms. The [purification analysis](six_word_cuts.md) also excludes perfectness of each of the other 20 cut pairs for this particular code.
