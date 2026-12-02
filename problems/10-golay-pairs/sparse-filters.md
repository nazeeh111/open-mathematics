# Sparse reciprocal filters at arbitrary degree

**Theorem.** Let $p$ be an odd prime, $\lambda^2=-1$ in $\mathbb F_p$, and let a filter $W$ with nonzero constant and leading coefficients satisfy $A W^*=\lambda B W$ for some nonempty finite binary words $A,B$ of equal length. Then $W$ has at least **four nonzero coefficients**. If it has exactly four, the prime must be **5**, regardless of degree or tap spacing. At every other odd prime at least five nonzero coefficients are necessary. The sharp four-tap lower bound is attained at five by a length-10 Golay seed.

This applies to both spectral factors of every binary Golay pair at every odd prime dividing its length, and also after removing their common factors with their own reciprocals. The bound concerns the number of occupied terms rather than the degree. The [degree-eight classification](global_filters.md) addresses a different restriction. We give the argument over all finite binary words; integer complementarity is unnecessary here.

Write $d=\deg W$ and normalize $w_0=1$. Multiplication of both words by a polynomial $1+z^n+\cdots+z^{(m-1)n}$ concatenates copies without altering the equation, so we may assume their common length $n>d$. Normalize $A_0=B_0=1$, replacing $\lambda$ by its negative and negating a row if necessary. Then $w_d=\lambda$. Exchanging $A,B$ and replacing $W$ by its reciprocal (rescaled to unit constant) exchanges the two sides of its support.

## A trinomial cannot occur

Take $W=1+c z^r+\lambda z^d$ with $0<r<s=d-r$. The coefficient at $r$ forces $c=A_r-B_r=2h$ with $h=\pm1$. Lift the root to $i$ and write $U=(A+B)/2$, $V=(A-B)/2$. At each word position exactly one of $U,V$ is a sign. Extend all words by zero outside the interval. The following integer components obey $E_j+\lambda F_j=0\pmod p$:
$$
 E_j=h A_{j-s}+U_{j-d},\qquad F_j=V_j-hB_{j-r}.
$$
They are half the real and imaginary coefficients of the lifted residual. Two components of magnitude one are impossible because $p$ would divide their norm two.

For $0\le j<r$, $V_j=0$. For $r\le j<s$, $E_j=0$ forces $V_j=hB_{j-r}$. For $s\le j<d$, $|E_j|=1$, which rules out $V_j=0$. Thus $U$ occupies precisely the first $r$ indices of the first $d$. For $d\le j<n$, if $U_{j-d}=0$ and $U_j\ne0$, again $|E_j|=|F_j|=1$. Hence occupancy cannot increase along any residue modulo $d$, and the last $d$ positions contain at most $r$ occupied positions of $U$.

Apply the same argument to the binary words $A'=B^*$ and $B'=-A^*$ with the **same** filter and root: reversing the equation and using $\lambda^{-1}=-\lambda$ gives $A'W^*=\lambda B'W$. Their first signs agree by the original leading-coefficient equation; a simultaneous negation can normalize them. Their agreement support is the reflection of the original disagreement support. Thus $U$ must occupy $d-r>r$ positions of the last $d$, contradiction.

The case $r>d/2$ follows by filter reversal. At $r=d/2$, separate indices modulo $r$ to obtain a nonempty binary word for a quadratic filter, already [excluded at every odd prime](low-degree.md). That reference also excludes binomials; a one-term filter would equate two signs with a scalar whose square is $-1$.

## Four taps

Normalize the inner coefficients as $c=w_r,b=w_s$ with $0<r<s<d$, taking $r\le d-s$. First suppose $r<d-s$. The coefficient at $r$ gives $c=\pm2$. Let $t=\min(s,d-s)$ and $D=A_t-B_t-cB_{t-r}$, an even integer of magnitude at most four. There are three cases for the second coefficient when lifting $\lambda$ to $i$:
$$
 b=D\quad(s<d/2),\qquad b=-iD\quad(s>d/2),\qquad b=(1-i)D/2\quad(s=d/2).
$$
They follow by inserting the new tap at index $t$; in the third case $1-i$ has norm two and is invertible at every odd prime.

When $r=d-s$, let $\delta=B_r-A_r$, $\tau=B_s-A_s$, $x=A_{s-r}$ and $y=B_{s-r}$. The equations at $r$ and $s$ give
$$
 c=\frac{-\delta+i(\tau-\delta x)}{2+i(x-y)},\qquad b=i(c+\delta).
$$
The denominator has norm four or eight. Thus in every shape a lift to Gaussian rationals with dyadic denominators exists. A zero lifted coefficient would also vanish in the field, so only nonzero lifts need to be considered.

For each lift there must be a nonzero coefficient of $A W^*-iBW$ over the complex numbers. Otherwise taking ordinary reversals and multiplying gives $AA^*=-BB^*$, impossible at the central coefficient. After clearing the dyadic denominator, the odd prime divides the integer norm of any nonzero residual. The [exact local check](four_taps.py) enumerates the two signs or a common out-of-range zero at each distinct delayed position; allowing these choices independently only enlarges the list. The actual delays matter here only through coincidences among $0,r,s,d-r,d-s,d$. Removing common powers of two from the two residual components gives the following results.

| Shape | Nonzero lifts tested | Maximum stripped norm | Possible primes congruent to one modulo four |
| --- | ---: | ---: | --- |
| Second tap before the midpoint | 8 | 25 | 5, 13, 17 |
| Second tap beyond the midpoint, unpaired | 8 | 25 | 5, 13, 17 |
| Second tap at the midpoint | 8 | 17 | 5, 13, 17 |
| Reflecting inner taps | 24 | 34 | 5, 13, 17 |

## Unpaired taps away from the midpoint

In the first two rows of the table, the half-residual has endpoint contributions $U_{j-d}$ in its real coordinate and $V_j$ in its imaginary coordinate. Its other imaginary contributions are signs of magnitudes $1,l$ at delays $r,t$; the real contributions have magnitudes $l,1$ at delays $d-t,d-r$, where $l=|D|/2$ is 1 or 2. In particular $r<t<d/2$.

At $j=d-t$ the real coordinate has magnitude $l$ and the imaginary coordinate has magnitude at most $2+l$. For $l=1$ no such norm is divisible by 13 or 17. For $l=2$ none is divisible by 17. Suppose $l=2,p=13$. Up to index $d-t-1$ the real coordinate is zero, so the imaginary one vanishes exactly. This makes $U$ occupied for $j<r$ and unoccupied for $r\le j<d-t$ because the delayed imaginary contributions have odd total parity in the latter range. For $d-t\le j<d-r$ the only permitted magnitudes are $(2,3)$, forcing $V_j=0$. For $d-r\le j<d$ the real magnitude is odd and at most three; only $(3,2)$ is possible, forcing $V_j\ne0$. Thus exactly $r+(t-r)=t$ of the first $d$ positions have $U_j\ne0$.

For $d\le j<n$, having $U_{j-d}=0$ and $U_j\ne0$ would make both residual coordinates odd of magnitude at most three. None of their possible norms $2,10,18$ is divisible by 13. The last $d$ positions can therefore contain at most $t$ agreements. Applying the same prefix count to $(B^*,-A^*)$ requires $d-t>t$ agreements there. This excludes 13 and completes the proof.

## Reflected inner taps

For support $0,r,s,r+s$, the strip test excludes both 13 and 17 at every spacing. Let $x_j=(A_j,B_j)$, extended by zero, and write the filter coefficient equation as
$$
 L_0(x_j)+L_r(x_{j-r})+L_s(x_{j-s})+L_{r+s}(x_{j-r-s})=0,
 \qquad L_k(a,b)=w_{d-k}a-\lambda w_k b .
$$
Repeat the word to length greater than $3r$. Form every possible strip of three consecutive columns spaced by $r$, in decreasing order of their indices. A strip is zero, fully occupied, or has one nonempty prefix or suffix of sign pairs. At least one fully occupied strip must occur.

For a strip $v=(a,b,c)$ define the two-entry signatures $H(v)$ and $T(v)$ by applying $L_0(x)+L_r(y)$ and $-L_s(x)-L_{r+s}(y)$, respectively, to each of the adjacent pairs $(a,b),(b,c)$. An actual strip is a directed edge $H(v)\to T(v)$. Strips separated by $s$ have matching signatures by the coefficient equation. Along each residue class modulo $s$ these edges form a finite walk from zero back to zero (after padding). Discard all strips whose endpoints cannot both reach zero and be reached from zero. Apply the same test to the overlap edges $(a,b)\to(b,c)$, which form walks along the step $-r$. Alternate the two deletions until stable. Each deletion preserves every occurrence in a finite word. The proof uses only the relative delays and so includes coincident *positions across different strips*, including rational ratios of the two gaps.

Run `python3 sparse_strips.py 3`. For each of the two roots at 13, all 20 nonzero-coefficient field lifts lose every fully occupied strip. At 17 all 24 do. At 5, ten candidates per root retain fully occupied strips. Survival is only a necessary condition. The [exact program](sparse_strips.py) computes all intersections by forward and reverse graph reachability.

For the remaining shape, [the midpoint argument](midpoint-strips.md) eliminates 13 and 17. Together the three shape classes establish the stated four-tap restriction.

The [reflected-tap classification](reflected-five-equal.md) and [midpoint classification](midpoint-strips.md) further show that each surviving Golay word in either class descends by a factor ten, including arbitrary dilations. The [asymmetric spacing certificates](tap-prefix-sat.md) cover the remaining domain, with two dilated quartic reductions at the spacing ratio $3:4:9$. Thus every four-term Golay filter descends by ten at five. Both factor orientations of a least outside-family pair have at least five occupied coefficients at every odd prime divisor.

The [orthogonal quaternary column theorem](quaternary-rank.md) strengthens the support bound for Golay inputs to six at every odd prime other than five. At 41 the short-lift bound gives seven.
