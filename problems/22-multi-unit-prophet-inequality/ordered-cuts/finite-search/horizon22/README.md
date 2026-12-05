# Strict decrease from 22 to 23 draws

For each integer $1\le k\le22$, the worst-case ratio obeys $\operatorname{val}(k,23)<\operatorname{val}(k,22)$. Together with the [previous horizons](../horizon21/README.md), this covers all 253 adjacent comparisons whose shorter horizon is at most 22.

For $2\le k\le17$, each archived integer record provides a feasible policy rectangle and a grid covering the unit interval. The [ordered-cut checker](../search.py) computes a uniform lower bound at 22 draws using shortest paths, concavity and rational tangent bounds between grid points. The same record supplies nonnegative layer weights for an ordinary finite-support law. Its exact Bellman value and expected top-$k$ sum at 23 draws give an upper bound on the longer-horizon infimum. The smallest certified separation, rounded downward to twelve decimal places, is $0.000242650019$ at $k=4$. [Layer-law derivation and replay](../../../extremal/beta-potentials/horizon17/low/README.md)

Run `python3 verify.py` in this directory to check every archived comparison using the standard library. Run `python3 generate.py` with SciPy to rediscover the records. Capacity one follows from the [one-selection theorem](../../../single-unit.md). Capacities 18 through 22 follow from the [first five adjacent comparisons](../../../near-capacity/five-rejections/README.md).
