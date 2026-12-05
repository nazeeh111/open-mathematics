# A bounded five-selection additive gap above 0.3114

The following rewards and intensities define a marked Poisson process on unit time. Its expected top-five sum exceeds its optimal expected online five-selection reward by more than $0.3114$.

| Reward | Intensity |
| ---: | ---: |
| $0.214$ | $2.244$ |
| $0.365$ | $1.695$ |
| $0.456$ | $1.535$ |
| $0.515$ | $1.489$ |
| $0.635$ | $1.009$ |
| $1$ | $2.959$ |

All decimals are exact. For a finite horizon $N$, give each listed reward probability equal to its intensity divided by $N$ and put the remaining probability at zero. For every $N\ge25000$ this version has additive gap strictly above $0.310$.

Run `python3 verify.py` to check both claims in exact arithmetic. The coarse online bound uses $32768$ Bellman updates with rounding upward on a $10^{-12}$ grid. Common refinement with that orbit bounds the Poisson online value above and bounds the finite online value above after adding $5W/N$, where $W$ is the intensity-weighted sum of the rewards. The [general refinement argument](../../fixed-rejections.md#the-sparse-discrete-approximation) applies to five slots as stated there.

At a layer of total intensity $\lambda$, the Poisson prophet's expected capped count is
$$5-e^{-\lambda}\sum_{j=0}^4(5-j)\lambda^j/j!.$$
The verifier bounds $e^{-\lambda}$ above by the reciprocal of the degree-64 positive Taylor sum for $e^\lambda$. It weights the resulting lower count by each reward gap and sums. The [finite binomial prophet](../../fixed-rejections.md#a-uniform-comparison-of-the-prophet-counts) dominates the Poisson one by concavity, so the same lower bound applies at every admissible finite horizon.

For specific horizons the verifier also exposes an exact finite prophet and a rounded Bellman upper endpoint. The complement $X=1-Y$ maps the five rejected original draws to the five selected savings. The original prophet denominator is $N-W-5+P_{N,5}(Y)$, so subtracting the certified savings gap divided by that denominator from one gives an upper bound on $\operatorname{val}(N-5,N)$.
