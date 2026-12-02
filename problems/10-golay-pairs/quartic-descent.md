# All-length descent for degree-four prime-five factors

This note combines the [finite quartic-filter classification](prefix-filters.md)
with an exact finite-language and Laurent-polynomial certificate. No priority
claim is made. The norm identity is the usual paraunitary/Turyn composition
identity; the verifier checks its particular ten-column matrices directly.

**Descent.** Let five divide the length. If a binary aperiodic Golay pair has either its common factor
or its coprime quotient of degree four over `F_5`, then its length is
`n=10m` and a binary Golay pair of length `m` can be recovered.

More precisely, for positive lengths divisible by five, the following are
equivalences of existence:

1. A length `n` pair with coprime quotient of degree four over `F_5`
   exists exactly when `n=10m` and a binary Golay pair of length `m` exists.
2. A length `n` pair whose full monic gcd over `F_5` has degree four
   exists exactly when `n=10m`, a binary Golay pair of length `m` exists,
   and **5 does not divide `m`**.

These are structural classifications in terms of smaller Golay lengths,
not an explicit solution of the unrestricted length conjecture.

## Which two binary rows enter the recurrence?

Use ordinary reciprocals in the width of each nonzero polynomial.
Write `X=gU,Y=lambda*g*U*` over `F_5`, with `lambda^2=-1`.
For the common-factor case `W=g`, the recurrence is
`A W*=lambda B W` with **`A=Y,B=X*`**.
For the quotient case `W=U`, use **`A=X,B=Y`** and the inverse root.
A single row reversal preserves complementarity. Both cases therefore
supply binary Golay rows `A,B` to the same finite-word problem.

## Exact accepted languages

The quartic-prefix calculation in `prefix_filters.py` is exhaustive,
including the determinant-singular prefixes at prime five. For each
root 2 and 3 it leaves 56 nonbinomial filters. Exactly eight admit any
positive-length binary word.

For each admitted filter, `quartic-descent.py` builds the coefficient
recurrence DFA, extracts its four accepted words of length ten, and
constructs a second DFA for arbitrary concatenations of those four
words, including the empty word. It then totalizes both automata with
a dead state and exhaustively explores their reachable product.
At every product state the acceptance flags agree. Hence the two
languages are exactly equal at **all lengths**. There is no test-length
cutoff. The product has 70 or 90 reachable states in the checked cases.

Consequently every nonempty accepted word has length `10m` and splits
uniquely into its ten-column blocks. The four blocks are `±v1,±v2`.
Let `u=(v1+v2)/2`, `v=(v1-v2)/2`, each regarded as a two-component
integer polynomial column of width ten. At every component-index
position exactly one of `u,v` is a sign. The four blocks are precisely
`e*u+f*v`, `e,f in {±1}`.

The certificate checks every Laurent coefficient of the Gram identities

```
u^dagger u = 10,
v^dagger v = 10,
u^dagger v = 0.
```

Here dagger transposes the column and replaces `z` by `1/z`.
Each product has support in lags `[-9,9]`, all checked as integers.
Given the decoded binary rows `E,F` of length `m`, the original rows are

`(A,B)^t = u(z) E(z^10) + v(z) F(z^10)`.

Thus

`AA^dagger+BB^dagger = 10*(EE^dagger+FF^dagger)(z^10)`.

True complementarity of `A,B` forces `E,F` complementary, since
substitution by `z^10` is injective. Conversely every binary Golay
pair `E,F` gives full binary rows `A,B` and constant norm `20m`.
This proves the descent and its converse for the quartic-filter class.

## The full-gcd qualification

The difference between a quartic filter and the full gcd matters when
5 divides the outer length. The following remaining identities are
all in `F_5[z]`, and are certified for each admitted filter and root.
Normalize `W0=1`. The verifier checks

`gcd(W,W*)=1`.

The first-component entries of `u,v` divide by `W`. Call their
quotients `alpha,beta`. In every case `k=deg(alpha)` is one or three,
`beta=kappa*G`, where

`G=z^(5-k)*alpha*`, `kappa^2=-1`, `gcd(alpha,G)=1`.

The second components are the corresponding quotients times
`lambda^(-1) W*`. Hence, putting `t=z^10`,

```
C = alpha E(t) + kappa G F(t),
A = W C,   B = lambda^(-1) W* C,
C* = G E*(t) + kappa alpha F*(t).
```

Indeed `deg C=10m-5`, so the stated reciprocal widths give exactly
the displayed formula. For the quotient convention,
`gcd(A,B)=C` up to a unit, and its quotient has degree four.
For the common-factor convention `X=B*,Y=A`,

`gcd(X,Y) = W*gcd(C,C*)` up to a unit.

If 5 does not divide `m`, the outer norm is
`EE*+FF*=2m t^(m-1)`, a nonzero monomial in `F_5[t]`. The identities

```
C E*(t) - kappa C* F(t) = alpha*(EE*+FF*)(t),
C* E(t) - kappa C F*(t) = G*(EE*+FF*)(t)
```

show that any common factor of `C,C*` divides both `alpha,G`, apart
from a power of `z`. Their constant coefficients are nonzero, and
`gcd(alpha,G)=1`; therefore `gcd(C,C*)=1`.

If 5 divides `m`, factor the outer pair over `F_5` as
`E=e H`, `F=mu e H*`, with `mu^2=-1`. This is the standard gcd
reduction applied at the outer length. Here `H` cannot be constant:
otherwise the two binary rows would differ by the scalar `mu=±2`.
Set `epsilon=kappa*mu`, which is a sign in `F_5`. Then

```
T = alpha H(t) + epsilon G H*(t),
C = e(t) T,   C* = epsilon e*(t) T.
```

The second summand of `T` has strictly larger degree, because
`deg G=5>k`; in fact `deg T=10 deg H+5>0`. Thus `C,C*` share a
nonconstant factor and the full gcd has degree greater than four.
This establishes exactly the qualification in the second equivalence.

## Controls and reproduction

Run `python3 quartic-descent.py` beside `low_degree.py`,
`prefix_filters.py` and `deflate.py`. It checks every admitted filter
at both roots (16 filter/root cases), all language equivalences,
every integer Laurent Gram coefficient, and the finite-field quotient
identities used above.

It independently checks the outer Golay rows and composed rows for
`m=1,2,10,26`, using both published length-10 seed classes and the
published length-26 seed. These give 80 positive controls. The quotient
degree is always four. The transformed full-gcd degree is four for
`m=1,2,26`, and 59 for the chosen `m=10` controls. This illustrates why
the qualifier `5 does not divide m` cannot be dropped.

Every conclusion about arbitrary length follows from the finite DFA
language equivalence and the symbolic norm/factor identities, not
from the positive examples. Lean verifies the filter-to-block implication and the block norm/descent for every listed quartic orientation. The two-way language classification, prime-filter completeness, and finite-field gcd identities also have executable or written checks as described above. [Kernel scope and replay](lean/filter-verification.md). No large enumeration is involved.

As a consequence, a smallest Golay length outside the known
`2^a 10^b 26^c` family cannot have a quartic gcd or quotient at prime
five: descent would give a smaller outside-family Golay length.
Together with the low-degree prime restrictions, both factor degrees
at every odd prime divisor of such a smallest counterexample must
be at least five. The existence of that counterexample remains open.
