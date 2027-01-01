# Learning a tree from deciding votes

`votes.py` uses Python 3.10 or later and the standard library. The caller supplies
the observations. A word is an integer in `range(1 << n)`. Each internal node
`(bit, low, high)` tests a one-bit mask and each leaf is 0 or 1. Use
`predict(tree, x)` to evaluate a tree.

## A correction that changes the learned rule

The target is the OR of two bits. The first batch makes the first bit alone
look perfect. The second batch contains one positive vote for each bit and
no example with both bits set.

```python
from fractions import Fraction as F
from votes import bounds, learn_unate, predict

plan = bounds(2, 3, 1, F(1, 4), sample_sizes=(2, 3))
result = learn_unate(plan, [[(0, 0), (1, 1)], [(0, 0), (1, 1), (2, 1)]])
first, last = result.stages
assert first.tree == (1, 0, 1)
assert last.root_votes == {1: F(1, 3), 2: F(2, 3)}
assert result.tree == (1, (2, 0, 1), 1)
assert [predict(result.tree, x) for x in range(4)] == [0, 1, 1, 1]
assert result.counts.rows == 5 and result.counts.queries == 0
```

At the root each positive label contributes +2 to a set bit and −2 to a
clear bit. The raw averages on the second batch are both zero. With those
scores the only choice is the majority leaf 1, wrong on one of four words.

Let `h` be the first tree. Its signed averages on the **whole cube** are
`(1, 0)`. Only word 2 has a nonzero residual `label - h(word)` in the second
batch. Averaging the signed residuals gives `(-2/3, 2/3)`. Adding the two
vectors and taking absolute values gives the reported scores. Both questions
are available and the final tree has zero uniform error. This tiny example
illustrates the calculation. The prescribed batches would contain 75,497,472
and 150,994,944 examples.

## Supplying data

Call `bounds(n, s, r, epsilon)` once to obtain a plan. Use a `Fraction` strictly
between zero and one for accuracy. The hidden tree has at most `s` leaves,
never repeats a bit on a path, and uses each bit at most `r` times across the
whole tree, with `1 <= r <= s`. The output keeps the path condition, the leaf
budget and the depth bound `plan.D`. Its read count can exceed `r`.

* For a unate target, complementing some fixed coordinates makes it increasing.
  The orientations may be unknown. Pass `learn_unate(plan, batches)` one
  iterable of `(word, label)` pairs per entry of `plan.goals`, with the respective
  lengths in `plan.samples`. The first predictor is 0. Each subsequent stage
  uses the previous tree and a fresh batch. On a face, intersect the positive
  leaves of that tree with the face to compute the exact signed averages.
  The sample correction always divides by the full batch size.
* For any Boolean target, `learn_paired(plan, centers, label)` takes exactly
  `plan.samples[-1]` words. It fixes all centers before calling `label`.
  It queries each center and then its neighbors in increasing mask order,
  including repetitions. A vote counts a center in the face whose label
  changes on that flip. This single stage fits the labels of the centers.

```python
from fractions import Fraction as F
from votes import bounds, learn_paired

plan = bounds(2, 4, 2, F(1, 4), sample_sizes=4)
result = learn_paired(plan, range(4), lambda x: x.bit_count() % 2)
assert len(result.stages) == 1 and result.counts.queries == 12
assert result.leaves == 4 and result.stages[0].mistakes == 0
```

The default schedule uses effective accuracy
`max(epsilon, 1 / 2**(n+1))`, stored as `plan.epsilon`. An error at most
`1 / 2**(n+1)` on the uniform cube forces exactness. The goals start in
`[1/2, 1)` and halve down to the effective accuracy. For each goal `rho`,
the batch size is the ceiling of `2**20 * s * plan.Q / rho`, where `Q` is
the ceiling of the binary logarithm of `96 * (n+1)**3`. In dimension zero
give just one label at word 0, or one center 0.

For experiments, `sample_sizes` accepts one positive integer for every batch
or a sequence with one positive count per goal. Use `early_levels` to set
the number of early levels, `face_cap` to lower the early limit per direction
and `direction_cap` to lower the late limit per face. Any override marks
`plan.experimental`. The success guarantee of at least 2/3 requires the
theorem's promises, prescribed schedule and independent uniform draws.
The examples and finite checks use small deterministic inputs.

## Reading a run

A face `(pins, value)` contains exactly the words with `x & pins == value`.
At depth `d < plan.D`, eligibility requires a vote of at least
`3 * plan.tau / (4 * 2**d)`. For `d < plan.a` each direction keeps its best
`plan.K` eligible faces on that level. Later each face keeps its best
`plan.M` eligible directions. Ties favor smaller face pairs or bit masks.
Both children enter the next level. Different orders reaching the same
face share one table entry.

The table minimizes the sum of actual sample mistakes at the leaves over
all permitted trees with at most `s` leaves. Ties favor fewer leaves, then
smaller bit masks and smaller left subtrees. A tied leaf predicts 0.
Each occurrence in the output is written separately.

`result.stages` records each goal `rho`, `tree`, `leaves`, `mistakes`,
`sample_error`, `root_votes`, and the `admitted` directions at every reached
face. The last tree and leaf count are also available on `result`.
`stage.counts` covers one stage and `result.counts` sums all stages.

| Counters | What they count |
| --- | --- |
| `rows`, `queries` | Labeled examples or centers, and actual oracle calls |
| `states`, `row_tests` | Reached faces and row membership tests |
| `bit_terms` | Sample terms examined across free bits on matching rows with nonzero residual or changing-bit mask |
| `intersections`, `prior_terms` | Positive leaves tested for intersection, and signed contributions from compatible leaves |
| `weak`, `early_dropped`, `late_dropped`, `splits` | Failed threshold, lost early ranking, lost late ranking, and permitted splits |
| `dp_entries`, `dp_trials` | Attainable face and leaf-count pairs, and child budget pairs tried including over-budget sums |
| `written` | All internal nodes and leaves written, counting copies |

## Cost and checks

Write `e` for the effective accuracy and `log` for a binary logarithm rounded
up. The depth limit is `D = log(16*s/e)` and the threshold scale is
`tau = e/(32*D)`. The read parameter enters through
`m = min(D, log(64*r*D/e))`. The last `min(D, 3*m)` levels use the local
ranking, whose limit `M` has bit length at most `L = log(128*D**2/e)`.

With the default bounds each level through depth `a` has at most `1 + 2*n*K`
faces. At most `3*m` further levels each multiply that bound by at most
`2*M`. For `N` observations each face uses at most `O((n+1)*(N+s))` work for
statistics and `O(n*s**2)` budget trials, plus sorting across a level.
This gives `2**O(D + m*L) * poly(n+1)` time with polynomial overhead for
rational input lengths. The number of labeled examples or centers is
`O((s/epsilon) * log(2*n+2))`. Paired access uses `n+1` calls per center.
The implementation keeps one batch in memory and retains the admitted
directions and written trees from all stages.

Run `python3 -B check_votes.py` in this directory. Full-cube checks cover
all 2,294 unate targets through four bits, including all 199 increasing
targets. Paired checks cover every target through three bits and all
increasing four-bit targets. On two bits the checker enumerates concrete
trees and independently recomputes ranks and empirical optima in 5,600
two-batch runs and 1,280 paired runs. It also checks threshold equality,
both ranking limits, nonadaptive query order, separate copies, majority
of five and parity of six.
