# Recovering a necessary surgery-knot polynomial

Suppose **one band takes 11n36 to the unknot**. The two-fold branched
cover is then an integral surgery on a knot $C$ in $S^3$. In the chirality
of the surgery calculation its coefficient is $+67$. This is a stronger
hypothesis than the existence of a smooth Möbius band. The
[cover, L-space and Casson–Walker computations](../surgery/) give
$g(C)\le34$ and $\Delta_C''(1)=344$. For an L-space knot the nonzero
coefficients of the normalized symmetric Alexander polynomial alternate
between $+1$ and $-1$ with positive leading coefficient.

Write $z$ for a primitive 67th root of unity in $\mathbb F_p$. For
integer surgery, the abelian Reidemeister torsion at a nontrivial
character is the value of the Alexander polynomial divided by
$(1-z)(1-z^{-1})$ up to the usual sign and monomial. The marking can
send the meridian to any generator. [Surgery formula and references](../surgery/)

The [folding script](fold.py) tries all generators up to inversion, each
common monomial shift and either sign. It sets $\Delta(1)=1$, then takes
the inverse 67-point Fourier transform. This recovers the coefficients
modulo $t^{67}-1$ in the finite field. The small integer coefficients are
recovered uniquely since the primes exceed twice every possible folded
coefficient. For a symmetric polynomial of degree at most 34 in positive
exponents, only residues $\pm33$ can represent two exponents each. The
degree-34 coefficient can be 0 or 1, so both lifts are tested. The
alternating-sign and normalization tests are applied to each lift.

At both primes the two lifts have genera 24 and 34. Writing $a_j$ for the
coefficient of $t^j$, the degree-24 candidate has $a_0,\ldots,a_{24}$

```text
1, -1, 1, -1, 1, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, 0, 0, 0, -1, 1
```

The other lift adds $-t^{33}-t^{-33}+t^{34}+t^{-34}$. Their
$\Delta''(1)=2\sum_{j>0}j^2a_j$ are respectively 344 and 478. Thus the
Casson–Walker equation selects the degree-24 candidate. Its full
cyclotomic torsion identity also passes by direct multiplication. These
are necessary conditions on $C$. No surgery knot or smooth cap is
constructed by the computation.

Run `python fold.py spectrum-269.txt` and
`python fold.py --prime 1609 spectrum-1609.txt` from this directory.
Run `python check.py` to repeat the complete 269-characteristic computation on a freshly built branched cover. Each file is the complete spectrum of the pinned triangulation in
[the cellular calculation](../surgery/torsion.py). That calculation also
checks a freshly built cover and a lens-space control.

As a separate check, [staircases.py](staircases.py) enumerates the
possible nonnegative steps of an L-space knot staircase from $V_0=8$ and
$\Delta''(1)=344$. If $D$ is the set of indices $j\ge0$ at which
$V_j-V_{j+1}=1$, the torsion-coefficient formula gives
$|D|=8$ and $\sum_{j\in D}j=82$. There are 38,837 such subsets of
$\{0,\ldots,33\}$. These moment conditions alone allow many shapes.

On the pinned $\mathbb F_{269}$ sample, the first eight characters together
with those moment and staircase constraints select the drop indices
$1,3,5,8,11,14,17,23$. The complete Fourier inversion above gives a
separate check without the $V_0$ constraint.
