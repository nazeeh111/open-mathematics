# Primitive short factors of the agreement selectors

In the [reciprocal-factor representation](even-factors.md), the four unsigned masks are $ga, ga^*, g^*a, g^*a^*$ with padded reciprocal widths, $P=a+a^*$, $Q=g+g^*$, and $PQ=J_n$. Assume $4\mid n$. By exchanging the factors and parametrizing the shorter side, take $d=\deg P<\deg Q$. Every possible pair has such a representation with $\gcd(a,P)=1$.

Indeed, $L=\gcd(a,P)=\gcd(a,a^*)$ is reciprocal: reversal permutes its irreducible factors with their common multiplicities, and $a(0)=1$ excludes a factor $z$. Divide $a,a^*,P$ by $L$, and multiply $g,g^*,Q$ by it. The four products remain the same, and the reduced short factor is still the shorter one. Its free polynomial has constant coefficient one, with zero at the final padded position.

Thus the normalized selector $T=aQ$ has $\gcd(T,J_n)=Q$. Conversely different primitive short assignments produce different $T$, since $Q$ is recoverable from $T$ and $a=T/Q$. Equivalently the shortest binary linear recurrence of the cyclic mask $T$ has length $d+1$: its denominator in the generating series $T/(1+z^n)$ after cancellation is $(1+z)P$, since $P(1)=0$ and $a(1)=1$.

## Exact assignment count

For a fixed reciprocal even-weight $P$, start with $2^{\lfloor d/2\rfloor}$ choices. Group the non-linear irreducible factors of $P$ into orbits under reversal. For each orbit let $H$ be the product of its distinct members. Multiply the initial count by $1-2^{-\deg(H)/2}$. For the factor $1+z$ multiply by one half if $d$ is even. If $d$ is odd the multiplier is one when $1+z$ occurs exactly once in $P$, and zero otherwise.

For justification, if one irreducible in an orbit divides $a$, it also divides $a^*$ and the whole reciprocal orbit divides $a$. For any product $D$ of these orbit polynomials, divisibility by $D$ leaves precisely the short assignments for $P/D$, by padded reversal. Their number is zero if $P/D$ has odd weight and otherwise $2^{\lfloor\deg(P/D)/2\rfloor}$. All nonlinear orbit degrees are even. Inclusion-exclusion therefore gives the indicated factors, including the stated correction when the orbit is $1+z$. For even $d$, reciprocity implies that $v_{1+z}(P)$ is even: the order of the first nonzero coefficient when expanding about 1 has the same parity as the degree of a reciprocal polynomial. This also follows by pairing reciprocal roots and counting the remaining copies of $1+z$.

At length 136 the previous 240,976,298,421 short assignments become **85,194,702,848** primitive ones. The [root-one restriction](eightfold.md) further requires $v_{1+z}(Q)=v_{1+z}(T)\ge2$, leaving **77,074,530,304**. The independent central-case and orientation arguments in that note reduce a search envelope to 69,524,783,104. These are counts before solving the partition and sign equations. Run `python3 primitive_factors.py 136`; explicit gcd checks for the short degrees give independent controls.
