# A uniform two-selection additive bound

Consider iid marks in $[0,1]$ arriving according to a homogeneous Poisson process of rate $n\ge9$ over unit time. Use the decreasing upper quantile $U$ of each mark, sampling inside ties. Divide time into eight equal intervals. When $j$ slots remain in interval $i$, accept if $nU\le a_{i,j}$, with rates given below.

| Interval | One slot | Two slots |
| --- | ---: | ---: |
| 1 | 1.1 | 1.9 |
| 2 | 1.1 | 2.3 |
| 3 | 1.3 | 2.6 |
| 4 | 1.4 | 3.4 |
| 5 | 1.6 | 3.7 |
| 6 | 3.0 | 4.8 |
| 7 | 4.2 | 5.2 |
| 8 | 6.2 | 8.9 |

At any layer with upper-quantile probability $q$, write $z=nq$. The Poisson prophet's layer count is $B(z)=2-(2+z)e^{-z}$. Let $A(z)$ be the expected selected count at this layer. The [rational verifier](verify.py) proves $B(z)-A(z)<0.188$ for all $z\ge0$ and $2-A(9)<0.188$.

To replay the calculation, keep just proposals with $nU\le9$. Their arrivals form a Poisson process of rate 9 with iid uniform marks on $[0,9]$. In each phase ignore outcomes with more than sixteen proposals for the purpose of bounding contributions from below. At the start of a proposal let $h_2,h_1$ be the visiting masses in the two live states. For a phase with rates $a_1,a_2$, one transition maps these to
$$h_2(1-a_2/9),\qquad h_1(1-a_1/9)+h_2 a_2/9.$$
The expected selected layer count on this proposal is $[h_2\min(z,a_2)+h_1\min(z,a_1)]/9$. For each possible phase count $d=0,\ldots,16$, sum the $d$ pre-proposal masses. Average these sums and the end distributions with lower bounds on $e^{-9/8}(9/8)^d/d!$. All coefficients propagated are nonnegative, so truncation and downward rounding bound $A$ from below. The verifier obtains the exponential lower bound from an odd Taylor polynomial with positive remainder. It checks the resulting concave piecewise affine lower coverage on the grid $0,1/20,\ldots,9$. The loss between endpoints is at most $(1/20)^2/8$ because $|B''(z)|=ze^{-z}\le1$ and coverage is concave. Beyond 9 the coverage is constant and the benchmark is at most 2.

**Finite-horizon transfer.** Let $V_{j,2}$ be the optimal expected online reward with exactly $j$ iid observations available and up to two selections. Revealing the entire Poisson time schedule in advance produces conditional optimum $V_{J,2}$, where $J\sim\operatorname{Pois}(n)$. By the [finite Bellman concavity proof](../../../thinning.md), $\mathbb E V_{J,2}\le V_{n,2}$. Therefore the finite online optimum dominates the Poisson policy, regardless of the bounded mark law.

It remains to correct the prophet count. At $0\le z\le9<n$ the finite prophet at $q=z/n$ has count
$$B_{n,2}(q)=2-\left(2+z/(1-z/n)\right)(1-z/n)^n.$$
Since $\log(1-x)\ge -x-x^2/[2(1-x)]$ for $0\le x<1$, and $1-e^{-h}\le h$, this exceeds $B(z)$ by at most
$$ (2+z)e^{-z}\frac{z^2}{2(n-z)}\le\frac{5}{n-9}.$$
The last inequality uses $e^z\ge z^2/2$ and $e^z\ge z^3/6$. At $z>9$ the finite count is at most two, already covered by the separate tail check. Integrating over reward heights in $[0,1]$ proves that the sharp bounded two-selection additive regret $b_{n,2}$ is at most $0.188+5/(n-9)$ for every $n>9$.
