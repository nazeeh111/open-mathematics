# Strict adjacent decrease through 17 draws

For every $1\le k\le T\le17$, the infima over all admissible IID laws satisfy
$$
 \operatorname{val}(k,T+1)<\operatorname{val}(k,T).
$$
The [previous triangle](../../../ordered-cuts/finite-search/triangle/README.md) covers 136 pairs. The 17 additional comparisons are accounted for as follows.

| Capacity at $T=17$ | Proof |
|---|---|
| 1 | [All one-choice horizons](../../../single-unit.md) |
| 2 through 13 | [Rational cutoff-policy and ordinary-law replay](../../../quantile-oracle/archive-replay.py) |
| 14 | [Two rational potential bounds](high/README.md) |
| 15 | [Two to three forced rejections](../../../near-capacity/three-rejections/README.md) |
| 16 | [One to two forced rejections](../../../README.md) |
| 17 | [Full-capacity endpoint](../../../coupling/README.md#endpoint-pairs) |

For capacities 2 through 13, the short lower bound comes from a policy with full coverage at every quantile, certified by testing a polynomial on each interval of linear coverage. The longer upper bound comes from exact Bellman evaluation of an ordinary law. Both objects are recovered from previously archived 17-draw records. In each case a rational number separates the resulting bounds. The [six explicit gap estimates](low/README.md) give an additional replay based on the short rectangle. At capacity 14, the displayed gap is at least $0.0027293331$.

From the problem folder run:

~~~sh
python3 quantile-oracle/archive-replay.py
python3 extremal/beta-potentials/horizon17/high/verify.py
~~~

This excludes all 153 pairs in the stated range. Horizons beyond the range still require a general comparison or a finite witness of reversal.

Nazeeh Abdul-Hadi selected the finite-horizon question and directed the verification and repository work. Codex derived the arguments, generated rational witnesses and implemented the replays. Separate Codex agents checked the policy oracle and the comparisons. The [catalogue](https://github.com/ordos-problems/ordos-problems.github.io/blob/main/api/problems/kunit-prophet-iid-monotonicity-in-T.json) listed Problem 58 as open with zero submissions on 3 December 2026.
