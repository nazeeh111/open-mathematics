# Classification for the centered swap of an alternating agreement pattern

Start with the even indices in $[0,2p-1]$. Replace the even member of the central pair $\{p-1,p\}$ by the odd member. A binary aperiodic Golay pair with this agreement set exists, for $p\ge2$, **exactly at lengths 4 and 10**. This class includes one of the two large-dimensional sign spaces that recur in the odd-fold searches.

## Any single swap from the even indices

More generally, replace the index $2a$ by its reflection $2b+1$, where $b=p-1-a$. The two signed sparse rows in the [selector reduction](odd-fold.md) partition that agreement set and have constant combined norm $p$. Choose the sparse row containing the unique odd position first, and normalize its sign there to $+1$. The resulting polynomials are
$$
 U=z^{2b+1}+F(z^2),\qquad V=G(z^2).
$$
Here $F,G$ are signed on a partition of the indices $0,\ldots,p-1$ except $a$. Separating the odd and even powers gives
$$
 F(y)=-y^{2b+1}F(y^{-1}),\qquad FF^\dagger+GG^\dagger=p-1 .
$$
Consequently $F(1)=0$ and $p-1=G(1)^2$. This square condition applies to every swap position. In particular it excludes all $p\equiv3\pmod4$.

For the centered swap at even $p\ge4$, we have $a=p/2$ and $2b+1=p-1$. Both endpoints of $[0,p-1]$ are present. The antisymmetry forces them both into $F$ or both into $G$. The correlation at lag $p-1$ then consists of a single nonzero product, contradicting the even-power identity.

## The unique partition at odd half-length

It remains to examine $p=4q+1$ with $q\ge1$. Now $a=2q$ and $2b+1=p$. Set $w=y^2$. The partition has exactly the supports in
$$
 F(y)=yA(w)-w^{q+1}A^*(w),\qquad G(y)=B(w)+y w^q C(w),
$$
where $A,B,C$ are binary polynomials of length $q$ and star is reversal in that width. The minus sign and reversal in $F$ follow from its antisymmetry.

Here is a proof that these supports are forced. They partition the compressed interval with just $2q$ missing. Set all coefficients of $A,B,C$ to one and reduce modulo two. The odd-power part of $UU^\dagger+VV^\dagger$ vanishes by the symmetry of $F$ in characteristic two. The even-power part is the singleton norm one plus $FF^\dagger+GG^\dagger$. In this latter sum the even powers of $y$ give four copies of $J_qJ_q^\dagger$, and the positive odd powers give $yw((J_q^*)^2+J_qJ_q^*)=0$ since $J_q^*=J_q$. The negative powers vanish by reflection. Thus the proposed unsigned partition has norm one modulo two.

Write $S=U+V$ over $\mathbb F_2$, reducing signs to their supports. With $L=\deg S$ and stars now in width $L+1$, the last identity gives $SU^*+S^*U+SS^*=z^L$. The gcd of $S,S^*$ divides $z^L$ and is one since $S(0)=1$. Any other partition coming from a binary pair has the same norm identity because $p$ is odd. Subtracting the two identities implies $S$ divides the difference of the two first parts. Their degrees are at most $L$, so they agree or are complements in $S$. Both first parts contain the unique odd position, which rules out the complement.

## A polynomial square

Return to integer coefficients. The even powers of $y$ in the compressed norm give
$$
 2AA^\dagger+BB^\dagger+CC^\dagger=4q.
$$
The odd terms with positive exponent are $yw(CB^*-(A^*)^2)$: each involves entries on opposite sides of the missing index. Consequently
$$
                     CB^*=(A^*)^2.
$$
By unique factorization in $\mathbb Z[w]$, write $B^*=e M P^2$, $C=e M Q^2$, $A^*=\pm M P Q$ for integer polynomials and $e=\pm1$. Indeed, take each common irreducible with the minimum of its two multiplicities; after removing this gcd the remaining multiplicities are even. All polynomials are primitive by their unit endpoints, and the signs of the two leading coefficients agree. The norm identity becomes
$$
 MM^\dagger(PP^\dagger+QQ^\dagger)^2=4q.
$$
Both factors are units in the rational Laurent polynomial ring. In particular $M$ is a monomial, and since $B^*(0)=\pm1$, it is the constant $\pm1$. Thus $B^*$ is an integer square up to sign. Its coefficient at index one would be even if $q>1$, contradicting that every coefficient is a sign. Hence $q=1$.

## Realizing the two lengths

- At length 4, `+++-` and `++-+`.
- At length 10, `+-+-++++--` and `++++-++--+`.

Direct comparison gives the stated agreement sets; the combined aperiodic autocorrelation at each positive lag is zero.
