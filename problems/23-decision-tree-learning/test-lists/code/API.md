# Learning from membership queries

[Paper](../lists.pdf#page=16) · [Python source](profiles.py) · [Run all checks](../verification.md)

Use Python 3.10 or later. The implementation uses only the standard library.
Run this example beside `profiles.py` to learn the OR of two disjoint pairs
of bits, each pair joined by AND.

```python
from fractions import Fraction
from profiles import evaluate, learn

def target(x):
    return (x & 3) == 3 or (x & 12) == 12

stats = {}
tree = learn(target, 4, 7, Fraction(1, 10), stats=stats)
assert all(evaluate(tree, x) == target(x) for x in range(16))
assert stats["queries"] == 22
```

`learn(oracle, n, s, epsilon=Fraction(1, 10))` assumes an increasing Boolean
function on `n >= 0` bits with a decision tree of at most `s >= 1` leaves.
The oracle receives an integer from zero through `2**n - 1` and returns
zero or one. Supply a fraction strictly between zero and one for the uniform
error tolerance. A leaf is `0` or `1`. A node `(bit, low, high)` tests the
one-bit mask `bit` and follows `high` when `x & bit` is nonzero.

By default the learner doubles its parameter guess. Each pass freezes the
known prime certificates. Discovering a missing pivotal pair restarts the pass.
All passes and trials share the same cache and budget of `(n + 1) * s` real
oracle calls. The default depth bound usually allows full depth on small
cubes, so these examples recover the target exactly. Union enumeration can
be exponential. The running-time guarantee depends on the structural
hypothesis, which the program does not test. The learner uses a separate budget for each
local search. It abandons a trial if a search or a path exceeds a checked bound.

## Optional keyword arguments

| Argument | Effect |
| --- | --- |
| `cores` | Use all six choices by default. Set `cores=False` for only rows and columns. |
| `k`, `b` | Set both positive integers to run one fixed parameter trial. |
| `h` | Replace the base-two log union threshold `128*k + 1`. Equality is allowed. |
| `search_limit` | Tighten the number of updates allowed per split search. |
| `mark_limit` | Tighten the marked-answer bound and recompute the depth cutoff. Requires fixed parameters. |
| `query_limit` | Tighten the total membership budget. The next excess call raises `QueryLimit` before reaching the oracle. |
| `stats` | Supply a dictionary for counts across passes and the last trial's parameters. |

The four experimental bounds accept nonnegative integers. Smaller limits can
cause rejection. Fixed trials raise `TrialRejected` on rejection. For example,
`learn(target, 4, 7, k=1, b=1, h=1, cores=False, stats=stats)` exercises both directions of
the search. It uses 23 calls, 24 upward updates and 12 downward updates. The counters are `queries`, `primes`, `trials`, `repairs`,
`rejections`, `up_steps`, `down_steps`, `splits` (ordinary tests),
`exhaustions` (exhaustion tests) and `cutoffs`. Last-trial fields are
`k`, `b`, `h` and `depth_limit`.

`unions(generators, cap=None)` maps each union to its smallest integer subset
mask. Generator zero uses the low bit. The cap counts the empty union and
overflow raises `TrialRejected`. Pass the resulting dictionary and the number
of generators `m` to `entropy_floors(table, m)` to get the successive
conditional entropies in bits, each multiplied by `m` and rounded down.
