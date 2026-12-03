# The 21-to-22 draw comparison

For every capacity $1\le k\le21$, $\operatorname{val}(k,22)<\operatorname{val}(k,21)$. The [earlier certificates](../through20/README.md) therefore extend to all 231 adjacent comparisons with shorter horizon at most 21.

At $2\le k\le17$, the shorter lower bound comes from a feasible rectangle of policy coordinates and certified cut inequalities over the whole quantile interval. To obtain the longer upper bound, the replay takes the shorter record’s dual layer weights, constructs their ordinary discrete law, and evaluates the optimal online and prophet rewards on 22 independent draws by exact arithmetic. [Layer-law construction](../../../extremal/beta-potentials/horizon17/low/README.md)

Fifteen records come from the existing archive. Only capacity 17 needs an additional witness. Run `python3 verify.py` for the standard-library replay, which prints a downward-rounded lower bound on each decrease. The smallest of these bounds is $0.000119373514$ at capacity two. Run `python3 generate.py` with SciPy to regenerate the additional record. Capacity one follows from the [one-selection theorem](../../../single-unit.md). Capacities 18 through 21 follow from the [first four adjacent comparisons](../../../near-capacity/four-rejections/README.md).
