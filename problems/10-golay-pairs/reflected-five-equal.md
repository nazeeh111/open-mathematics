# Equal-magnitude interior coefficients at prime five

**Theorem.** Let a four-term reciprocal filter at prime five have reflected interior exponents. Normalize its constant coefficient to one. If the ordinary equation $AW^*=\lambda BW$ has a nonempty finite binary word, one interior coefficient lies in $\{1,-1\}$ and the other in $\{2,-2\}$. This holds for all distinct positive spacings and either root of minus one.

Normalize both first signs to $+1$ by choosing the sign of the root and, when needed, negating a row. The endpoint is then $w_d=\lambda\in\{2,3\}$. Write
$$W=1+c z^r+b z^s+\lambda z^{r+s},\qquad 0<r<s.$$
The words may be concatenated with themselves any number of times since the same geometric sum multiplies both sides. Assume their length exceeds $6(r+s)$. Put $x_j=(A_j,B_j)$ for word indices and zero at negative indices. The following necessary finite system already excludes all eight same-magnitude choices of $(c,b)$ at each root.

For each $k=ir+js\ge0$ with $-6\le i,j\le6$, impose
$$ L_0(x_k)+L_r(x_{k-r})+L_s(x_{k-s})+L_{r+s}(x_{k-r-s})=0,\qquad
 L_t(a,b')=w_{r+s-t}a-\lambda w_tb'.$$
All variable indices have labels $ur+vs$ with $-7\le u,v\le6$. The domain at a negative label is just the zero pair. The domain at zero is the initial pair $(1,1)$, and at a positive label it is the four sign pairs. Equal labels denote the same variable.

Only the weak order of the labels affects feasibility, including comparisons with zero, which is itself a label. An order changes only at $r/s=(v'-v)/(u-u')$ for two label coefficient pairs. Thus every possible change strictly between zero and one is among the reduced fractions of denominator at most 13. There are 57 such fractions, with 58 complementary open intervals. On each open interval all signs, identifications, and equations stay the same up to variable renaming. Testing the 57 boundary points and the mediant in each interval therefore covers every positive integer spacing pair, including all common dilations.

For each of the 115 rational samples, form the system above. For each equation enumerate the at most $5^4$ symbol tuples, retaining those whose weighted sum vanishes modulo five. Intersect each variable domain with the projection of the compatible tuples in its current equation. Revisit all affected equations after a change. An empty projection disproves satisfiability. When propagation stabilizes, choose a remaining non-singleton domain and test each choice recursively. Each branch fixes a symbol and never enlarges a domain. A solution remains in one branch at each split and survives every projection; conversely compatible singleton domains give a solution. Thus the search decides the finite system exactly.

[The executable](reflected_five_equal.py) tests $\lambda=2,3$ and $c,b\in\{m,-m\}$ for each $m=1,2$. Each of the sixteen coefficient cases has zero feasible slope samples. The mixed-magnitude length-ten example $r=1,s=3,c=1,b=3,\lambda=2$ passes the same test as a positive control. Run the following in the problem folder with Python 3.10 or later.

~~~sh
python3 reflected_five_equal.py
~~~

Consequently every reflected four-term filter over $\mathbb F_5$ admitting a positive word falls under the [mixed-magnitude reduction](reflected-five.md), which gives a signed weight-five descent and a necessary interval tiling. The prefix calculation concerns all finite binary words satisfying the modular equation; it makes no assumption of Golay complementarity.

## Complete reflected-filter classification

The same finite systems classify the remaining coefficient pairs directly. With $0<r<s$, the mixed case $cb=\lambda$ factors as $(1+cz^r)(1+bz^s)$. The binomial with coefficient $\pm1$ is reciprocal up to sign. Cancelling it leaves a binomial, which cannot admit a positive word. Otherwise $cb=-\lambda$. At both roots the prefix verifier gives the following entire list. Each stated fraction is a boundary point. Every open interval cell is rejected.

| Coefficient at $r$ | Coefficient at $s$ | Admitted $r/s$ |
| --- | --- | --- |
| $c=\pm1$ | $b=-\lambda/c$ | $1/3,2/3$ |
| $c=\pm2$ | $b=-\lambda/c$ | $1/4,1/3$ |

For each point and coefficient assignment, divide the exponents by their gcd. The verifier checks coprimality of the resulting polynomial with its reciprocal and reconstructs a positive length-ten Golay word, with exact integer aperiodic lags. The compressed filter has degree four or five. The all-prime classification and integer Gram descent in the [companion proof](filter-descent.pdf) therefore apply. Every complementary word for any dilation yields a smaller binary Golay pair of length $n/10$. The [tiling proof](reflected-five.md) obtains the same four ordered ratios and descent by independent equations and exact-cover enumeration, ordering the gaps by coefficient magnitude instead of numerical size.
