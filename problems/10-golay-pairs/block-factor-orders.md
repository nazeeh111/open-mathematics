# How a certified block descent changes the two factor degrees

This calculation applies to a two-column block code of width $L$ from [the filter descent](quartic-descent.md). Its real polynomial columns $u,v$ have integer Laurent Gram matrix $LI_2$. Each of $\pm u\pm v$ gives a pair of full binary rows in width $L$. Over an odd prime field $\mathbb F_p$ with $p\mid L$, assume the coefficients of every block obey $AW^*=\lambda BW$, where $W$ has degree $d$, unit endpoints, $\gcd(W,W^*)=1$, and $\lambda^2=-1$. We use ordinary, ascending-order row polynomials. A star uses the actual degree unless a padded width is specified.

For binary outer Golay rows $E,F$ of length $m$, the block output is
$$ (A,B)^t=uE(z^L)+vF(z^L). $$
Its quotient degree at $p$ is exactly $d$. If $p\parallel L$, the full gcd of the singly reversed pair $(B^*,A)$ has degree
$$
 \deg\gcd(B^*,A)=
 \begin{cases}
 d,&p\nmid m,\\
 L-1+L\deg\gcd(E,F^*),&p\mid m .
 \end{cases}
$$
In particular, an exact small gcd and an exact small quotient are distinct assertions at lengths divisible by $p^2$.

**Proof.** The half-sum and half-difference defining the columns preserve the filter equation since $p$ is odd. Therefore $u=(W\alpha,\lambda^{-1}W^*\alpha)^t$ and $v=(W\beta,\lambda^{-1}W^*\beta)^t$ by coprimality. Over the rationals the Gram identity gives $v=\epsilon z^s(-u_2^\dagger,u_1^\dagger)^t$ for $\epsilon=\pm1$: the determinant of the two-column matrix has constant Laurent norm $L^2$ and hence equals $\epsilon Lz^s$. The union of the supports of the two columns fills the interval $[0,L-1]$ and the displayed relation reflects it around $s/2$, forcing $s=L-1$. Reducing modulo $p$ now gives $\beta=\kappa\alpha^\#$, where $\#$ reverses in width $t+1=L-d$ and $\kappa^2=-1$. Interchange $u,v$ (and $E,F$) if needed so that $\alpha(0)\ne0$. Then $\beta(0)=0$, $\deg\alpha<t$ and $\deg\beta=t$, by disjointness of the two first-component supports. Swapping $E,F$ preserves the degree of $\gcd(E,F^*)$ by reversal.

Put $C=\alpha E(z^L)+\beta F(z^L)$. Then $A=WC$ and $B=\lambda^{-1} W^* C$, proving the quotient statement. For the reversed pair the full gcd is $W\gcd(C,C^*)$ up to a unit. If $p\nmid m$ and $p\parallel L$, no reciprocal common factor may divide all four row polynomials, by the [modulo-$p^2$ argument](prime-factors.md). Hence $C,C^*$ are coprime.

If $p\mid m$, write $E=eH$, $F=\mu eH^*$ with $(H,H^*)=1$ and $\mu^2=-1$ by the odd-prime factorization. Write $e_L=e(z^L)$ and similarly for $H_L,(H^*)_L$. Since $\mu\kappa=\pm1$, reversal of the two terms gives
$$
 C=e_L D,\qquad C^*=\mu\kappa\,(e^*)_L D,\qquad
 D=\alpha H_L+\mu\beta(H^*)_L .
$$
The term involving $\beta$ has strictly higher degree, so $\deg D=t+L\deg H$. Substitution preserves polynomial gcds up to units by Bézout's identity. Finally $\deg\gcd(E,F^*)=\deg H+\deg\gcd(e,e^*)$. Combining the degrees proves the formula.

For comparison, at any prime $r\nmid L$ the Gram identity makes the two-column matrix invertible over $\mathbb F_r[z,z^{-1}]$. The full gcd of the output rows at $r$ is $\gcd(E,F)(z^L)$ up to a unit, since the outer and output rows have unit endpoints. In particular its degree is multiplied by $L$.

[seed_filters.py](seed_filters.py) checks the four-block language and each Laurent Gram coefficient for the filters obtained from **both** binary row factors of the two length-10 seeds and the primitive length-20 and length-26 seeds in Borwein and Ferguson's classification. It checks both roots of minus one and constructs binary control pairs at $m=1,2$ and at an outer multiple of the prime, using both orientations of one outer row. It checks the displayed gcd and quotient degrees on every output. The degrees tested are $4,5$ at each length-10 seed; $7,12$ at length 20; and $8,17$ at length 26. For the degree-17 filters the exact language equivalence checks 101,100 reachable paired automaton states at each root. These particular high-degree filters force descent even though other filters of the same degree have not been classified. [Borwein and Ferguson, Theorem 1.2](https://www.norbertwiener.umd.edu/crowds/documents/borwein_ferguson.pdf)
