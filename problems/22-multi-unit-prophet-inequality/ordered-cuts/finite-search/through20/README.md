# Adjacent-horizon comparison through 20 draws

For every $1\le k\le T\le20$, the infima over known IID nonnegative laws of finite positive mean satisfy $\operatorname{val}(k,T+1)<\operatorname{val}(k,T)$.

The [previous range](../../../extremal/beta-potentials/horizon17/README.md) accounts for 153 pairs through $T=17$. At each of $T=18,19,20$, the [one-choice comparison](../../../single-unit.md) covers $k=1$ and the [first four adjacent steps](../../../near-capacity/four-rejections/README.md) cover $T-3\le k\le T$. The remaining 42 comparisons use 57 distinct horizon games. These disjoint sets cover $153+15+42=210$ pairs.

Run `python3 verify.py` in this directory. The standard-library replay checks the archive contains precisely the expected games, computes rational lower and upper bounds using the [finite-search verifier](../README.md), and subtracts each longer upper bound from its shorter lower bound. The lower bound controls every quantile between adjacent grid points using tangents to the concave binomial benchmark. The upper bound controls every policy by a rational mixture of cuts. The search uses SciPy for discovery only and can be repeated with `python3 generate.py`.
