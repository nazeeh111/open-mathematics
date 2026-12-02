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
