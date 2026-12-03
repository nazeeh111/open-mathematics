# A ternary trinomial obstruction at prime 17

**Theorem.** Over the field of 17 elements, let $P$ have exactly three nonzero coefficients and nonzero constant coefficient. Let $\lambda^2=-1$. There is no nonzero pair of finitely supported polynomials $U,Y$, with coefficients in $\{0,1,-1\}$, satisfying $P^*U+\lambda P Y=0$. The degrees and spacings are arbitrary. Here $P^*$ is the reversal of $P$ without conjugation.

Consequently an aligned six-term filter $W=P+\lambda z^D P^*$ with these ternary channel conditions cannot admit a finite positive binary word at 17. The test below also settles all four exceptional, unaligned rows of the degree-through-27 search. The full replay of that search and the retained-row check together exclude every six-tap filter at 17 through compressed degree 27. Six-tap shapes outside these stated cases remain open at larger compressed degree. [Degree search and reproduction](six_tap_degree17.py) · [Retained-row transcript](certificates/six-degree17-capped.log.gz) · [Checker](six_tap_clusters.py)

## Reduction and first coefficient

Write $P=1+cz^r+bz^s$, with $0<r<s$, by scaling. Removing the common initial zero positions of $U,Y$, the first equation requires both initial letters to be signs and $b=\sigma\lambda$ for $\sigma=\pm1$. Negating $Y$ interchanges the two roots, so we may use $\lambda=4$.

For $r<s-r$, the first delayed term in the equation, after dividing by $\lambda$, is $cY_0$ at position $r$. The undelayed term is $\sigma U_r+Y_r$, an integer between $-2$ and 2. Thus $c$ has a lift in $\{1,-1,2,-2\}$. If $s-r<r$, take the normalized reciprocal $P^*/b$ and exchange the two rows, negating one of them. This preserves the ternary problem and places the interior term before the midpoint. In the original orientation the first-delay test bounds the residue $c/\lambda$.

## Integer coordinates and a counting contradiction

Lift $\lambda$ to the Gaussian integer $i$ and $b$ to $\sigma i$. At position $j$ the real and imaginary components of $P^*U+iP Y$ are
$$E_j=U_{j-s}-\sigma Y_{j-s}+cU_{j-s+r},\qquad
F_j=\sigma U_j+Y_j+cY_{j-r}.$$
All out-of-range letters are zero. Since $E_j+\lambda F_j=0$ modulo 17, the integer norm $E_j^2+F_j^2$ is divisible by 17.

For $|c|=1$ the magnitudes are at most three. No nonzero sum of two such squares is divisible by 17. If every residual vanishes over the Gaussian integers, reverse the polynomial equation (padding $U,Y$ to a common width), multiply it by the original equation rearranged as $P^*U=-iP Y$, and cancel $PP^*$. This gives $UU^*+YY^*=0$; its central coefficient is the sum of the squares of all letters, a contradiction.

For $|c|=2$ the magnitudes are at most four. The allowed pairs of magnitudes are $(0,0),(1,4),(4,1)$. Call a position a single when just one of $U,Y$ is nonzero. A double is plus if $U_j=\sigma Y_j$ and minus if $U_j=-\sigma Y_j$. At a single $j$, $F_j$ is odd, so $|E_j|=4$ requires a minus double at $j-s$. Also $E_{j+s}$ is odd, so $|F_{j+s}|=4$ requires a plus double at $j+s$. Writing $N$ for the number of singles and $M,L$ for the minus and plus counts, translation is injective and gives $N\le M$ and $N\le L$.

At a nonsingle $j$, $F_j$ is zero or has magnitude four. Therefore $Y_{j-r}$ is occupied precisely when $j$ is a plus double: exactly one of $\sigma U_j+Y_j$ and $cY_{j-r}$ being nonzero would give magnitude two. Likewise, at a nonsingle $j$, $U_{j+r}$ is occupied precisely when $j$ is a minus double, by $E_{j+s}$. Let $u,v$ count the singles in $U,Y$, respectively, so $N=u+v$. Counting $Y_{j-r}$ over all positions gives $L+M+v\le L+N$. Counting $U_{j+r}$ gives $L+M+u\le M+N$. Consequently $N\le M\le u$ and $N\le L\le v$. These inequalities force $N=0$ and then $L=M=0$. The [checker](six_tap_clusters.py) independently enumerates every local signed pattern in these implications.

## The centered middle coefficient

When $s=2r$, a nonzero channel modulo $r$ gives the order-two equation for $P=1+cz+bz^2$. For each $c=1,\ldots,16$ and $b=\pm4$, build a directed graph whose state contains the last two ternary column pairs. Append any of the nine possible column pairs when the next coefficient vanishes modulo 17. A finite nonzero word, with two terminal zero pairs appended, would give a path from zero back to zero through a nonzero state. Forward reachability and backward reachability intersect only at the zero state in all 32 graphs. This completes the theorem. At prime five, the same algorithm has all 81 states on paths from zero back to zero for $P=1+z+2z^2$, $\lambda=2$. The checker includes an explicit nonzero nine-column ternary word for that control.

## Consequence at every larger split prime

For every odd prime $p$ admitting $\lambda^2=-1$, a ternary trinomial as in the theorem can only admit a nonempty word at **five or thirteen**. At equal spacing, only five is possible. These restrictions apply to $W=P+\lambda z^D P^*$ at every spacing; the exact prime-17 calculation above supplies the case at which the largest unequal-spacing norm could cause an exception.

For unequal spacing the same first-delay argument, reversing if needed, gives integer $c=\pm1,\pm2$. Thus $|E_j|,|F_j|\le4$. At least one norm is nonzero by the complex reversal argument. The only prime divisors congruent to one modulo four of any nonzero such sum of squares are $5,13,17$. The prime-17 count already eliminates that possibility.

At equal spacing, evaluating the first delayed equation at $r$ and using $Y_0=-\sigma U_0$ gives $c(1-\sigma\lambda)U_0=-\lambda(\sigma U_r+Y_r)$. Thus $c$ is the reduction of $k(\sigma-i)/2$ for some $k\in\{-2,-1,1,2\}$, since $(1-\sigma i)(1+\sigma i)=2$. After clearing the denominator, the local integer residual coordinates are
$$2(U_{j-2r}-\sigma Y_{j-2r})+k(\sigma U_{j-r}+Y_{j-r}),\qquad
  2(\sigma U_j+Y_j)+k(\sigma Y_{j-r}-U_{j-r}).$$
At least one residual is nonzero. The two middle terms share the same ternary column. Enumerating the $2\cdot4\cdot3^6$ signed local assignments and factoring their nonzero norms gives exactly the possible split primes $5,13,17$. At 13 and 17 the order-two graph has only the zero state in its reachable and coreachable intersection for every lifted middle coefficient. Replacing the root by its negative negates $Y$, so one root per field suffices. The prime-five positive control proves that the centered prime restriction is sharp.

## Application to the six-tap scan

For $W=P+\lambda z^DP^*$, set $U=(A+B)/2$, $V=(A-B)/2$ for the two binary rows. Expanding $AW^*=\lambda BW$ gives $z^D P^*U+\lambda P V=0$. Since $P(0)=1$, $z^D\mid V$. Put $Y=V/z^D$ to obtain the theorem's equation. Dropping the disjointness imposed by the original binary rows enlarges its language. For the requested example with coefficients $(1,6,13,1,7,4)$ at $(0,1,2,14,15,16)$, $P=1+6z+13z^2$, $D=14$. The graph has 13 reachable states, of which only the initial zero state can return to zero.

Each retained filter is reconstructed from the original coefficients before applying a test. Among all 8,578 retained cases, 6,272 fail the required endpoint ratio, 2,064 fail the first unpaired delay, and 232 fail a centered graph. In six more cases choosing the reflected interior exponent as a tap of $P$ produces a centered graph that also excludes the filter.

The other four have exponents $(0,7,13,14,20,27)$. The direct finite check explores every viable binary prefix beginning at $(1,1)$. At a new position it explicitly tries all four sign pairs and retains a child exactly when the ordinary coefficient of $AW^*-4BW$ vanishes. No branch reaches width 23. Concatenation of any genuine finite positive word would provide arbitrarily long admissible prefixes. The exact counts include the one-column initial node.

| Interior coefficients in ascending order | Greatest viable prefix length | Prefix nodes |
| --- | ---: | ---: |
| $(3,12,5,12)$ | 21 | 40,959 |
| $(5,14,14,3)$ | 22 | 43,007 |
| $(12,5,12,14)$ | 22 | 43,007 |
| $(14,3,3,5)$ | 21 | 40,959 |

The checker verifies a known length-ten binary example at prime five, including the full padded polynomial equation and all nine ordinary autocorrelation sums. Run it from this directory with Python 3 and assertions enabled.

~~~sh
python3 six_tap_clusters.py
~~~

The subsequent [finite-window proof at 13](ternary-trinomials.md) settles the unequal-spacing case there as well. Taken together the arguments leave exactly the prime five for a nonzero finite ternary reciprocal trinomial word.
