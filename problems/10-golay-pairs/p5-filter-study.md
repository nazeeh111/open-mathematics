# Primitive degree-one through degree-eight filters over the field of five

A primitive filter here is a polynomial (W) over (mathbb F_5), with
(W(0)=1) and (gcd(W,W^*)=1), where star reverses in its degree.
It accepts a pair of binary rows (A,B) of equal length when
(AW^*=lambda BW), with (lambda^2=-1).
Changing the root from 2 to 3 negates (B) and preserves all the lengths
and complementarity conclusions.

The prefix computation enumerates each solution of the finite-field
systems, including singular systems. Any nonempty accepted word has
length at least (deg W+1) since (Wmid A), so it has the prefix used
in the computation. Its first column may be made to have (A_0=1)
by negating both rows. The deterministic recurrence checks all remaining
columns and the zero tail. A product comparison with the block-language
automaton proves equivalence at all word lengths for each listed filter.

| Degree | Primitive prefix filters | Filters with nonempty accepted words | Shortest word | Shortest mirror word | Shortest blocks per filter |
|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 0 | | | |
| 2 | 6 | 0 | | | |
| 3 | 10 | 0 | | | |
| 4 | 42 | 8 | 10 | 10 | 4 |
| 5 | 174 | 8 | 10 | 10 | 4 |
| 6 | 586 | 4 | 20 | 40 | 4 |
| 7 | 2,074 | 4 | 20 | 20 | 4 |
| 8 | 8,638 | 8 | 20 | 20 | 16 |

In every admitted case, the full language is free concatenation of the
shortest blocks. The degree-4 and degree-5 blocks are all from the two
known length-10 orbits, four filters per orbit. The degree-7 blocks are
all in the known primitive length-20 orbit. In each of these cases the
four blocks are (pm upm v) with Laurent Gram identities
(u^dagger u=v^dagger v=L) and (u^dagger v=0), for block length
(L). Thus the exact **complementary word lengths** for each such filter
are (Lm) with a binary aperiodic Golay pair of length (m), by decoding
the two outer sign rows or encoding any such rows.

For degree 6 the four blocks are again (pm upm v), but the checked
Gram entries are (u^dagger v=0) and
(u^dagger u=v^dagger v=20-5(z^{10}+z^{-10})).
The norm of an arbitrary concatenation factors as this nonconstant
Laurent polynomial times the outer two-row norm in (z^{20}).
The first factor is a nonunit in the Laurent polynomial ring,
so the norm cannot be a nonzero constant. Thus these four filters
accept no binary Golay pair at any length.

For degree 8 each filter is (W_0(z^2)) for one of the eight admitted
quartics (W_0). Its 16 length-20 blocks are exactly all interleavings
of two independent length-10 blocks of (W_0). Eight are Golay,
from the appropriate doubled length-10 orbit, and eight are non-Golay.
This refutes a universal description by four signed Golay blocks.

## Dilation and complementary arrays

Suppose a primitive filter (W_0) has exactly the block language
described above with Gram columns (u,v) and (Lge2).
For every integer (kge1), the complementary binary words accepted
by (W_0(z^k)) have length (kLm) and are in reversible
correspondence with binary aperiodic complementary pairs of rectangular
arrays of size (k	imes m).

Indeed the recurrence for (W_0(z^k)) splits into (k) independent
residue channels. Their lengths differ by at most one and each is a
multiple of (L), so they must all have the same length (Lm).
Decode each channel into two rows of (m) signs. Denote their entries
by (e_{r,j},f_{r,j}) for (0le r<k, 0le j<m).
The original word is the polynomial column
[
u(z^k)E(z)+v(z^k)F(z),qquad
E(z)=sum_{r,j}e_{r,j}z^{kLj+r},quad
F(z)=sum_{r,j}f_{r,j}z^{kLj+r}.
]
Its norm is (L(EE^dagger+FF^dagger)) by the Gram identities.
Different two-dimensional displacements have different exponents
(kL,Delta j+Delta r): the difference of any two
(Delta r)'s has magnitude at most (2(k-1)<kL).
Thus aperiodic complementarity of the pair of arrays is equivalent
to ordinary aperiodic complementarity of the word. The displayed
substitution encodes any such arrays and reverses the decoding.

For (k=2), the [binary array desubstitution](gray-projection.md#binary-array-formulation)
gives existence of the required arrays exactly when a binary Golay pair
of length (m) exists. In particular, from (X,Y) of length (m)
take arrays with successive rows ((X,Y)) and ((X,-Y)).
Therefore for **each** admitted degree-8 filter the exact
complementary word lengths are (20m) with a binary Golay pair of length (m).

## Filter degree and full gcd

For primitive (W), write (A=WC) and (B=lambda^{-1}W^*C).
Then the exact coprime quotient degree of the pair (A,B) is (deg W).
In the other convention, for the pair (X=B^*,Y=A), the full monic gcd
is proportional to (Wgcd(C,C^*)), so the filter classification
does not by itself give the exact full-gcd degree spectrum.
The verifier records both quantities for the constructed degree-8
controls at (m=1,2,10) at every filter and checks both roots
by explicit sign negation. The quotient degree is eight in every
control. The full gcd degree is eight at (m=1,2) and 119 for the
constructed controls at (m=10), using both length-10 seed orbits.
These measurements concern the displayed completion, so they leave
the exact full-gcd degree spectrum open.

Run the following from this problem directory with Python 3.10 or later,
with assertions enabled.

```sh
PYTHONDONTWRITEBYTECODE=1 python3 p5_filter_study.py
```

The calculation independently compares its prefix solution sets through
degree four with the generic Gaussian-prefix solver. It verifies all
Laurent coefficients of the Gram identities, the exact 16-way
interleaving correspondence in degree eight, and the two-dimensional
and ordinary aperiodic correlations of the constructive controls.
It also reconstructs the smaller binary pair by the rational-gcd
array desubstitution, from the decoded arrays and from a second
construction of the arrays.
