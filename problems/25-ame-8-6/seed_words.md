# Pauli translates of the seven-site seed

No two Pauli translates of Shi, Zhang, Zhao and Li's seven-site state at
(q=3) are orthogonal under all errors on three sites. The maximum size
of a family with this property is one. Thus six translates cannot be
used as the conditional vectors of a maximally entangled eighth site. [Seed, equations (2), (7), (14), and (31)](https://arxiv.org/html/2608.01011v1).

Write the seed as
$$
\psi=2^{-1/2}\sum_{a=0}^1 |a_L\rangle\,Z^{ac}|G\rangle,
\qquad c=(1,-1,1,0,0,0,0).
$$
Let (C) be the binary simplex code and (D=C\cup(C+\mathbf 1)=C^\perp).
Both binary Pauli labels (x,z) may be reduced modulo (C) since the
corresponding Pauli generators in (C) fix both Steane basis states.
With (X^rZ^s) as the ternary Pauli convention, define
$$
t=s-\Gamma r,\qquad \kappa=c\cdot r.
$$
Expanding the quadratic graph phase at the translated basis label shows
that the ternary Pauli sends (Z^{ac}|G\rangle) to
(\omega^{-a\kappa} Z^{ac+t}|G\rangle), up to an overall phase independent
of (a). The branch phase (kappa) is needed in addition to the ordinary
graph label (t). The exact screen covers (16^2 3^8=1{,}679{,}616)
binary and ternary quotient labels.

For each pair of binary quotient labels, the verifier explicitly sums
signs ((-1)^{z\cdot u}) over the 16 binary support words (u). A term
can contribute only if moving (u) by (x) stays in the support. If (u)
belongs to logical branch (a) and (u+x) belongs to branch (b), its
matching ternary graph label is (t=(b-a)c) by character orthogonality.
The two branch coefficients for that label add with relative phase
(omega^{-\kappa}). At (kappa=0) the coefficients add as integers.
At (kappa\ne0) their sum can vanish only when both are zero, since the
coefficients are integers and (omega^{-\kappa}) is nonreal.

On a three-site set (S), the binary local errors add any two binary
support masks in (S), reduced modulo (C). The ternary local errors
add the span of ((e_i,0)) and ((-\Gamma_i,c_i)) for (i\in S).
The verifier translates every nonzero bare-seed Pauli character by
these local error spaces. The union over all 35 supports contains
every quotient label. Thus any relative Pauli between two translates
has a nonzero matrix element after insertion of some Pauli supported
on three sites. Pauli operators span the local operator space, so this
violates three-erasure orthogonality. Conjugation by a fixed Pauli
preserves local supports, which gives the assertion for every pair of
translates.

The script also runs a smaller sufficient test that projects away
(kappa). Diagonal logical branches with residual binary (x,z\in C)
have equal signs and therefore never cancel for any (kappa).
Off-diagonal matching labels (t=\pm c) select a single branch for
residual (x\in C+\mathbf 1) and (z\in D). These two cases alone cover
all (16^2 3^7=559{,}872) projected labels. Both exact checks return zero
compatible labels. [Verifier](seed_words.py).
