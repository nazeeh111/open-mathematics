# One rejection and the three-draw value

The optimal worst-case ratio with two choices in three iid draws satisfies

$$0.9336531698\ \le v(2,3)<0.9336531699.$$

The lower endpoint uses exact rational polynomial certification. The upper endpoint uses a finite four-atom law. Run `python3 verify.py` in this directory to check both endpoints.

## The one-rejection formula

Write $n=k+1$ and scale the law to unit mean. Since values are nonnegative, an optimal policy may be taken to accept exactly $n-1$ draws, so it minimizes the expected value of the one rejected draw. Write $S(t)=\Pr(X>t)$, $a_1=1$, and

$$a_{j+1}=\mathbb E[\min(X,a_j)]=\int_0^{a_j}S(t)\,dt.$$

With $j+1$ observations left and the rejection still unused, rejecting the observed value costs $X$ and continuing has conditional expected cost $a_j$. This proves the recurrence and identifies the online reward as $n-a_n$. The offline reward is $n-b$, where $b=\int_0^\infty S(t)^n\,dt$ is the expected minimum.

For a nonconstant law the $a_j$ strictly decrease and stay above the essential infimum. The unit mean is strictly above that infimum. Whenever $a_j$ is above it, $\min(X,a_j)$ is strictly greater than it with positive probability and is strictly less than $a_j$ with positive probability. The constant law has ratio 1.

At fixed threshold array, the ratio $(n-a_n)/(n-b)$ increases with $b$. Jensen's inequality on the intervals cut out by $0,a_{n-1},\ldots,a_1=1$ gives

$$b\ge B=
\frac{a_n^n}{a_{n-1}^{n-1}}
+\sum_{j=1}^{n-2}\frac{(a_{j+1}-a_{j+2})^n}{(a_j-a_{j+1})^{n-1}}.$$

The interval averages of $S$ are nonincreasing from left to right. Keeping $S$ constant at these averages on the respective intervals preserves the threshold recurrence. To preserve the mean, put the remaining survival area $1-a_2$ above 1 in a constant tail of height $\varepsilon>0$ and length $(1-a_2)/\varepsilon$, followed by zero survival. The last interval average permits arbitrarily small positive $\varepsilon$, since positive area above 1 implies positive survival on the last interval. The resulting $b$ equals $B+(1-a_2)\varepsilon^{n-1}$. Thus the exact worst-case ratio is the infimum of $(n-a_n)/(n-B)$ over admissible threshold arrays, with the constant-law value 1 included. Equivalently, the arrays are strictly decreasing positive $a_j$ starting at 1 for which the interval averages lie in $(0,1]$ and are nonincreasing from left to right. The step survival construction proves sufficiency.

## Two choices in three draws

Let $p,q$ be the interval averages on $[0,a_2]$ and $[a_2,1]$. The relation $a_2=pa_2+q(1-a_2)$ gives $a_2=q/(1-p+q)$. Also $a_3=pa_2$ and $B=p^3a_2+q^3(1-a_2)$. For $0<q\le p<1$, the limiting ratio is

$$R(p,q)=\frac{3(1-p+q)-pq}{3(1-p+q)-p^3q-q^3(1-p)}.$$

The denominator is positive on this domain because it equals $(1-p+q)(3-B)$, and $B\le1$.

For $L=0.9336531698$, the verifier subtracts $L$ times the denominator of $R$ from its numerator. It subdivides the entire unit square into dyadic boxes, stopping on each box when all sixteen rational tensor-product Bernstein coefficients are nonnegative. Each polynomial equals the weighted sum of those coefficients with nonnegative Bernstein basis functions on its box. The verifier closes the cover with 106 boxes, which proves $R\ge L$ on the admissible domain.

For the upper endpoint, take $p=0.76277870$, $q=0.47414221$ and $\varepsilon=10^{-6}$, with $a_2=q/(1-p+q)$. The law has support $0,a_2,1,1+(1-a_2)/\varepsilon$ and the respective probabilities $1-p,p-q,q-\varepsilon,\varepsilon$. The verifier checks unit mean and computes the online and offline rejected expectations on this law using exact fractions. Its ratio is below $0.9336531699$.
