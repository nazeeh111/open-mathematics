# From four to five rejections at every capacity

For every integer $k\ge1$ the exact worst-case IID ratios satisfy
$$
 \operatorname{val}(k,k+5)<\operatorname{val}(k,k+4).
$$
The shorter bound applies to every known nonnegative law of positive finite mean, and the longer upper bound uses the optimal policy on a specified law. Combined with the [preceding four steps](../four-rejections/README.md), this proves strict decrease whenever $k\le T\le k+4$.

| Capacities | Evidence for the adjacent comparison |
|---|---|
| $1\le k\le17$ | The shorter horizon $k+4$ is at most 21, covered by the [finite triangle](../../ordered-cuts/finite-search/horizon21/README.md). |
| $18\le k\le1699$ | A [direct finite quantile policy](finite/README.md) guarantees a rational bound over all short laws. An ordinary six-mark savings instance has a strictly lower ratio at the longer horizon. |
| $k\ge1700$ | The [large-capacity proof](bridge/README.md) bounds finite short regret above by $0.286+2/k+10/(k-3)$ and finite long regret below by $0.3114-5W/(k+5)$, where $W=6.165401$. The two bounds separate at 1700 and move farther apart. |

An [eight-phase policy](four-savings/README.md) gives a uniform upper bound of $0.286$ for bounded four-selection Poisson additive regret. A [six-mark law](five-savings/README.md) gives a lower bound of $0.3114$ for five selections. The finite corrections in the large-capacity proof account for the change in count distribution and the cost of reserving four draws on which to complete the required rejections. Under the two normalizations, the original short prophet denominator is at least $k$ and the original long witness denominator is below $k$, giving strict separation of the finite ratios.

From this directory, replay the certificates using Python 3 and its standard library:

~~~sh
python3 four-savings/verify.py
python3 five-savings/verify.py
python3 finite/verify.py
python3 bridge/verify.py
~~~

Nazeeh Abdul-Hadi selected the finite-horizon problem and directed the model, verification and repository requirements. Codex derived the comparisons and generated the policy rates, witness and replay programs. Separate Codex agents checked the short bound, long witness, finite conversions and arithmetic. This is a partial resolution of the [catalogued problem](https://github.com/ordos-problems/ordos-problems.github.io/blob/main/api/problems/kunit-prophet-iid-monotonicity-in-T.json). An unrestricted finite violation must have $k\ge2$ and $T\ge\max(22,k+5)$.

The [Lean 4 check](lean/README.md) verifies the capped-count smoothing derivative for arbitrary horizon and cap. The stochastic model, finite policy certificates and final ratio comparison remain outside this formalization.
