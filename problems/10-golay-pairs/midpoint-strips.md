# Midpoint four-tap filters

For a binary word satisfying the [reciprocal filter equation](sparse-filters.md), a four-tap filter with an interior tap at the midpoint occurs precisely at prime five among odd prime fields admitting a square root of minus one. This remains true when the word itself must be a Golay pair. At the spacing ratio $r:s=1:2$ it cannot occur even there.

Reverse the filter if necessary and put its taps at $0,r,s,2s$ with $0<r<s$. The coefficient lifts in the linked note give the normalized filter
$$W=1+2hz^r+\ell(1-i)z^s+iz^{2s},\quad h=\pm1,\quad |\ell|\in\{1,2\},$$
where $i$ specializes to the chosen square root of $-1$. By concatenating copies of any accepted word, take its length greater than $2s$. Let $U=(A+B)/2$ and $V=(A-B)/2$, and extend by zeros. The half residual at index $j$ has real and imaginary parts
$$E=U_{j-2s}+hA_{j-2s+r}+\ell V_{j-s},\qquad F=V_j-h B_{j-r}-\ell U_{j-s}.$$
Its squared norm $E^2+F^2$ must vanish modulo the prime. For $0\le j<s$ the real part vanishes, and the imaginary part must be zero over the integers at primes 13 and 17. Thus exactly the first $r$ positions have $U$ occupied among the first $s$.

At prime 13, if $2r<s$, take $j=s+r$. Then $|E|=|\ell|$ and $|F|\le2$. Their norm lies strictly between zero and 13. If $2r>s$, take $j=2s-r$. Then $|E|=1$ and $|F|\le4$, and none of $1,2,5,10,17$ is divisible by 13. At equality, splitting into residues modulo $r$ gives a positive word for a quartic with taps at $0,1,2,4$. The eight possible filters exhaust $h,\ell$ and their finite automata have zero accepting states accessible by a positive word. The finite check runs at both square roots.

At 17 with $|\ell|=1$, both components have magnitude at most three at every position, including the zero padding. The only divisible norm in this set is zero. Thus the complex residual would vanish identically. Reversing its polynomial equation and multiplying by the original gives $(AA^*+BB^*)WW^*=0$, impossible at the center coefficient of $AA^*+BB^*$. When $|\ell|=2$, take $j=2s-1$. Since $s-1\ge r$, the midpoint contribution to $E$ is a sign times two and its other nonzero contribution is a sign. Hence $|E|\in\{1,3\}$ and $|F|\le2$, which gives no multiple of 17.

The [local check](midpoint_strips.py) verifies the norm lists and runs the quartic automata at both square roots. For the finite spacing ratio it also excludes every lifted filter at prime five. All other primes except five, thirteen and seventeen were excluded by the spacing-independent Gaussian lift bound in the linked note.

At prime five take $r=3$, $s=4$, $i=3$ and $W=1+3z^3+3z^4+3z^8$. The length-ten rows
$$A=(-1,-1,1,1,-1,1,-1,1,-1,-1),\qquad
B=(-1,-1,1,-1,-1,-1,-1,-1,1,1)$$
satisfy the filter equation and have zero summed integer autocorrelations at all nine positive lags. The script checks all polynomial coefficients and all lags. This filter has a reciprocal factor with coefficient list $(1,2,4,2,1)$, leaving the primitive quartic $(1,3,0,4,3)$. The example establishes sharpness for general four-tap midpoint filters. The existence of a primitive midpoint filter with a Golay word would be a stronger assertion.

## Classification at five for all spacings

In the above normalization the only positive-word cases are $\lambda=3$, $\ell=1$, $h=\pm1$ and $r/s=3/4$. In particular every four-tap midpoint filter admitting a positive word has a nonconstant reciprocal factor. Both cases force descent to a binary Golay pair of length $n/10$ when the word is complementary.

For the spacing classification use coefficient equations at all nonnegative positions $k=ir+js$, with $-m\le i,j\le m$. Concatenate copies of a positive word so that its length exceeds every sampled index. Normalize its first letter to $(1,1)$. At each participating position the domain of its letter is the singleton zero column at negative indices, the specified column at index zero, and the four sign columns at positive indices. Each equation has exactly the five input positions
$$k,\quad k-r,\quad k-s,\quad k-(2s-r),\quad k-2s.$$
The direct polynomial coefficient list at these five delays is $(1,2h,\ell(1-\lambda),0,\lambda)$, and the reversed list is its reversal. Only tuples satisfying the coefficient equation modulo five are retained. Repeated domain projection deletes letters with no support in an equation. If this leaves several possibilities, split exhaustively on a single position. Every successful assignment therefore satisfies the whole sampled system, and exhausting the children proves absence of a prefix.

The coefficient pairs of every participating index lie in $[-m-1,m+1]\times[-m-2,m]$. The differences in either coordinate are at most $2m+2$. Consequently every change of sign, equality or order occurs at a rational slope with reduced denominator at most $2m+2$ (and numerator smaller since $0<r/s<1$). Including $0,1$ as boundary cuts, test all interior cut points and one mediant in every open interval. Slope cells sharing only inequalities have the same finite constraint problem throughout their interior.

At $m=8$ there are 203 cells per coefficient choice. The only surviving singleton is $3/4$ for $\lambda=3,\ell=1,h=\pm1$. For $\lambda=3,|\ell|=1$ and either $h$, the additionally surviving open intervals are $(3/4,13/17),(13/17,10/13),(10/13,7/9)$. The cuts at radius 12 include every coarse cut. Each of those four coefficient choices gives nine finer cells inside the three open intervals, and all 36 refinements fail. The two surviving singleton systems remain feasible. Run the [exact symbolic verifier](midpoint_prefix.py) to reproduce all 3,248 coarse tests and 38 refinements.

Writing $(r,s)=(3d,4d)$, the filters are $W_-(z^d)$ or $W_+(z^d)$, where $W_-=1+3z^3+3z^4+3z^8$ and $W_+(z)=W_-(-z)$. Both admit positive words. For the undilated cases take the example above and its alternating modulation. For dilation, interleave $d$ copies of the corresponding word in distinct residue classes. Cancellation of the common reciprocal factor leaves a dilated admitted quartic at prime five. The exact four-block quartic language, Gram computation and array projection give a binary complementary pair of smaller length $n/10$ from any complementary input, for every $d$. [Quartic descent](quartic-descent.md) · [Dilation theorem and projection](filter-descent.pdf)
