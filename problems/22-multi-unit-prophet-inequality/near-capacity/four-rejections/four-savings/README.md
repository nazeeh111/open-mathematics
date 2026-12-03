# A certified bounded four-selection regret above 0.2708

A marked Poisson process on a unit interval with these rewards and intensities has expected top-four reward minus optimal online four-selection reward strictly greater than **0.2708**. Consequently the bounded Poisson additive constant satisfies $\gamma_4>0.2708$.

| Reward | Intensity |
| ---: | ---: |
| 256/1000 | 2335/1000 |
| 410/1000 | 1815/1000 |
| 498/1000 | 1675/1000 |
| 608/1000 | 965/1000 |
| 1 | 2300/1000 |

For every integer $N\ge100000$, the iid law assigning probability $\lambda_i/N$ to reward $a_i$ and its remaining probability to zero also has additive four-selection prophet regret strictly greater than 0.2706. Complementing the observations yields $\mathrm{val}(N-4,N)<1-0.2706/N$.

## Exact certificate

Run `python3 verify.py`. All acceptance assertions use integer or rational arithmetic; floating-point numbers appear only in descriptive output. `search.py` is optional floating-point candidate discovery and is not part of the certificate.

Write $W=\sum_i\lambda_i a_i$, $\Lambda=\sum_i\lambda_i$, and
$$C(d)=\sum_i\lambda_i(a_i-d)^+.$$
The finite online recursion on $j=1,\ldots,4$ slots is
$$v_j^+=v_j+L^{-1}C(v_j-v_{j-1}),\qquad v_0=0.$$
The verifier takes $L=16384$ steps and rounds every resulting coordinate upward to the grid $10^{-12}$. The update is order preserving when $L\ge\Lambda$, so this bounds the exact Euler endpoint from above.

These Euler endpoints bound the Poisson online value from above. Indeed on each exact orbit from zero the slot marginals are ordered and increase in time, so each coordinate's drift decreases in time. Splitting any step into equal smaller steps can only decrease the final vector, using order preservation. Refinements converge to the finite-dimensional Poisson Bellman ODE $v'_j=C(v_j-v_{j-1})$. This proves the asserted online upper bound without any numerical ODE assumption.

For each reward gap with cumulative intensity $\lambda$, the Poisson prophet capped count is exactly
$$4-e^{-\lambda}(4+3\lambda+\lambda^2+\lambda^3/6).$$
The reciprocal of $\sum_{j=0}^{64}\lambda^j/j!$ bounds $e^{-\lambda}$ from above. Summing across reward gaps gives the rational prophet lower bound in the verifier. Its difference from the rounded online upper exceeds 0.2708.

For the finite iid assertion, Bernoulli counts dominate Poisson counts of the same mean in concave order, so the finite prophet is at least this Poisson prophet lower bound. The common-refinement argument in the [three-selection certificate](../../three-rejections/upper-instance/README.md) applies with four coordinates: the exact finite online endpoint is at most the $L$-step endpoint plus $4W/N$. Each coordinate's drift starts at $W$, decreases, and its differences telescope over refinement blocks; nonexpansiveness propagates the resulting error. The verifier checks that subtracting $4W/100000$ still leaves a gap above 0.2706, proving every stated finite horizon simultaneously.
