# The fourth adjacent step at every capacity

For **every integer $k\ge1$**,
$$
 \operatorname{val}(k,k+4)<\operatorname{val}(k,k+3).
$$
Both values are infima over all known IID nonnegative laws of finite positive mean. Combined with the [previous near-capacity comparisons](../three-rejections/README.md), this settles every step whose shorter horizon is at most $k+3$. Any violation of the general conjecture must have $k\ge2$ and shorter horizon at least $\max(18,k+4)$.

| Capacity | Lower bound at $k+3$ and upper bound at $k+4$ |
|---|---|
| $1\le k\le14$ | The shorter horizon is at most 17. The [complete finite triangle](../../extremal/beta-potentials/horizon17/README.md) proves strict decrease. |
| $15\le k\le999$ | One [finite rejection policy and five-mark witness](finite/README.md) separate the infima at $1-51/(200k)$. |
| $k\ge1000$ | A [finite analytic comparison](bridge/README.md) bounds short additive regret above and long additive regret below for every capacity simultaneously. |

The large-capacity proof uses [an eight-phase three-selection policy](three-savings/README.md) with worst bounded Poisson additive regret below $0.239$, and [a four-selection law](four-savings/README.md) with bounded Poisson additive regret above $0.2708$. At the finite cutoff 1000, the corresponding short regret upper bound is below $0.249059$ and the long regret lower bound exceeds $0.250629$. The former is nonincreasing with $k$ and the latter is increasing. The short prophet denominator is at least $k$ under mean-one normalization. The long witness has original prophet denominator below $k$. These directions turn the additive bounds into strict separation of the optimized ratios. The gap between the Poisson constants alone would only give an eventual statement.

Replay from this directory with Python 3 and the standard library:

~~~sh
python3 three-savings/verify.py
python3 four-savings/verify.py
python3 finite/verify.py
python3 bridge/verify.py
~~~

The [Lean 4 project](lean/README.md) checks the capped-count complement, the coverage-slack identity, the tail quotient and interpolation implications, and the final strict ratio comparison under the supplied bounds. The probability model and the numerical certificate replays are outside that formalization.

Nazeeh Abdul-Hadi selected the finite-horizon problem and directed the model, verification and publication requirements. Codex derived the comparisons, searched for the rate table and discrete witness, and produced the replay artifacts. Separate Codex agents checked both numerical bounds, the conversions back to the original reward model and the finite-capacity replay. The [ORdős catalogue](https://github.com/ordos-problems/ordos-problems.github.io/blob/main/api/problems/kunit-prophet-iid-monotonicity-in-T.json) still lists the general adjacent-horizon problem as open. The [published finite-horizon framework](https://arxiv.org/html/2205.00588v5) identifies the original layer-coverage program.
