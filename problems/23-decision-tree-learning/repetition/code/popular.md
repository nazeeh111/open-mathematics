# Popular restrictions in Python

`popular.py` implements the statistics, search and state cap from the
[paper](../repeat.pdf). It uses only the Python 3.10+ standard library. Run this example
in the directory containing the module.

```python
from fractions import Fraction
from popular import bounds, learn_paired, learn_unate, predict

def majority(x):
    return int(x.bit_count() >= 3)

words = range(32)
rows = [(x, majority(x)) for x in words]
args = dict(s=20, r=20, epsilon=Fraction(1, 2))
fit = learn_unate(5, rows, **args)
assert fit.leaves == 20 and fit.counts.queries == 0
assert all(predict(fit.tree, x) == y for x, y in rows)

edges = learn_paired(5, words, majority, **args)
assert edges.counts.queries == 192 and edges.estimated_cost == 0
print(fit.counts)
print(bounds(5, **args).examples)
```

## Inputs and results

A word is an integer from 0 through `2**n - 1`. Use a positive leaf budget
`s`, a read bound `1 <= r <= s` and a dyadic `Fraction` strictly between 0
and 1. A read bound limits the occurrences of each variable in the whole
witness tree. The learner receives no witness.

- `learn_unate(n, examples, **args)` takes pairs `(word, label)`. It needs no
  queries or orientation information. Each coordinate must be nondecreasing
  or nonincreasing throughout the cube for the correlation identity to hold.
- `learn_paired(n, words, label, **args)` takes words and a Boolean function.
  For each occurrence it calls `label` on the word, then on all its one-bit
  flips in increasing bit order. All calls precede the search.
- Both modes keep duplicates. Supply nonempty data. For `n=0` the first mode
  reads just the first pair, and the second ignores `words` and calls `label(0)`.
- `bounds(n, **args)` returns the depth `D`, popularity parameter `m`, thresholds
  `tau` and `eta`, the sufficient IID example count `64*(n+1)*2**(16*D)` (one
  label at dimension zero) and the state cap. It never draws examples.

The result contains an explicit `tree` with `leaves` leaves. Each test is
`(bit, low, high)`, where `bit` is a one-bit mask. The leaves are 0 or 1.
`admitted[(fixed, value)]` lists the splits accepted at the face
`x & fixed == value`. Each face is stored once regardless of pin order.

Optional `m` in `0..D` overrides the theorem's choice. Test (ii) is omitted
at `m=D`. A positive `state_cap` can lower the formula's cap. If inserting
both children would exceed the cap, the result has `capped=True`, a partial
dictionary and a best root constant. These experimental limits may sacrifice
accuracy. The effective parameters are in `result.bounds`.

## Costs and work

For a depth-`d` face and `N` rows, let `q` be its count of positive examples
times `2**d / N`, clipped to 1. The costs of leaves 0 and 1 are `q` and
`1-q`. The budget search averages children with weights one half. It keeps
the minimum for each feasible exact leaf count through `s` and prefers fewer
leaves at a root tie. All costs are exact multiples of
`1 / (N * 2**min(n,D))`.

`estimated_cost` is this search objective. `sample_error` counts actual
mismatches divided by `N`. With rows `[(0,0), (0,0), (1,1)]` on one bit and
budget 2 the stump has estimated cost 1/6 and sample error 0. The two costs
agree on a complete uniform cube.

For `A` stored faces the search takes
`O(A * (N*(n+1) + n*s**2))` arithmetic and dictionary operations and
`O(N + A*(n+s))` stored records, plus the output. This counts a mask or a
cost as one item. Bit lengths matter for very large inputs. `counts` records
rows, actual queries, distinct states, row-to-face tests, and `bit_terms`
(matching row and free bit pairs at expanded faces, including zero terms).
`weak` and `unpopular` count rejections in gate order. `splits` counts stored
splits. `dp_entries` counts stored face and size pairs, and `dp_trials` counts
child size pairs considered, including over-budget pairs.

## Finite checks

Run `python3 -B check_popular.py`. The checker independently enumerates ternary
faces and benchmarks all budgets from 1 through `2**n` against the minimum
Hamming distance to all truth tables at those budgets. It covers all 199
increasing functions on 0–4 bits in both modes and all 278 functions on 0–3
bits in paired mode. It also tests 2,681 nonempty input complement masks
across the increasing targets at their minimum exact budgets.

On majority of five with `m=1` the checker enumerates 1,446 admissible tree
shapes and verifies 180 popularity rejections. For example, fix the first
three bits to 1, 0, 0. Flipping the fourth changes the label exactly when the
fifth is 1. The conditional influence is 1/2, but the joint mass is 1/16,
below one quarter of the global influence 3/8. The reduced search has best
error 3/16. The default search recovers the target exactly.

The checker also uses parity, skewed samples, cap and threshold boundaries,
and 2,048 independent uniform draws with replacement in both modes. It audits
the realized objectives. These finite runs do not establish an accuracy
guarantee for small samples or for budgets below the witness size. The module
does not implement deterministic low-discrepancy sampling or a query cache.
