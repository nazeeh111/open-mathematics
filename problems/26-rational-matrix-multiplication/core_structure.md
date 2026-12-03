# Slice algebra of the 16-term DPS core

The core consists of one-based slots 4, 9, 12, 15, 17, 19, 22, 25, 28,
32, 34, 35, 38, 40, 44 and 48 from `baseline48.json`. The script
`core_structure.py` computes an exact coordinate chart on each of the three
eight-dimensional factor spans. Each coordinate chart is a linear
isomorphism on its span, so the compressed tensor has the same rank.

In each slice direction take an invertible rational slice combination
$S$, and right-normalize each of the eight slices as $A_i S^{-1}$.
The script finds such an $S$ by exact elimination. It then computes the
dimension of the generated unital matrix algebra modulo 101, reducing
each rational coefficient with the inverse of its denominator. A rank
certificate modulo 101 gives a rational rank lower bound because these
denominators are units modulo 101. The generated algebra reaches dimension
64 in every mode, so each rational algebra is all of $M_8(\mathbb Q)$.
Its commutant consists of scalars, also verified directly by solving the
commutation equations modulo 101.

A change of bases in the two matrix modes simultaneously conjugates
the normalized operators. Changing the choice of invertible slice also
preserves the generated unital algebra. If a second normalized slice is
$T$, then $T^{-1}$ belongs to the first algebra by Cayley–Hamilton.
The slices with the second normalization are $A_iS^{-1}T^{-1}$.
Reversing the two normalizations gives the reverse inclusion.

For a nontrivial tensor direct sum, an invertible slice must be
invertible in each block, and the normalized slices preserve the block
decomposition. The full matrix algebra certificate excludes this
possibility. In the left-multiplication orientation of an associative
unital eight-dimensional algebra, normalizing by an invertible slice
gives an eight-dimensional slice space closed under multiplication.
The exact certificates in all modes therefore also exclude an
associative unital algebra isotope, including two copies of
$M_2(\mathbb Q)$ and $M_2$ over a quadratic field. They leave the
rank-15 question open.

Run `python3 core_structure.py` to reproduce `core_structure.txt`.
