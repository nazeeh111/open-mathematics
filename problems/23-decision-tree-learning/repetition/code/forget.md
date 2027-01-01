# Exact trees from membership queries

Run this example beside [forget.py](forget.py) with Python 3.10 or later.
The two conjunctions share one bit. Only the standard library is needed.

```python
from forget import evaluate, learn

def target(x):
    return (x & 7) == 7 or (x & 60) == 60

stats = {}
tree = learn(target, 6, stats=stats)
assert all(evaluate(tree, x) == target(x) for x in range(64))
assert (stats["g"], stats["queries"]) == (0, 27)
assert (stats["cost"], stats["leaves"]) == (16, 14)
```

`learn(oracle, n, *, stats=None)` assumes a fixed increasing Boolean function
on `n >= 0` bits. The oracle receives an integer in `range(1 << n)` and returns
a Boolean or the integer 0 or 1. Monotonicity is a promise. The learner needs
no tree, size, depth or repetition bound. A leaf is 0 or 1. A tuple
`(bit, low, high)` follows `high` when `x & bit` is nonzero. Every internal
occurrence is a separate tuple, and no path asks a bit twice.

## What the learner keeps

A prime certificate is a minimal set of required ones forcing a positive
answer, or of required zeros forcing a negative answer. An uncovered word
adds one prime and restarts the current guess. Only certificates establish
coverage. Cached answers from minimizing a prime save calls. Completed face
checks stay valid as certificates accumulate.

A face fixes some ones and zeros. Pairs of opposite certificates meeting
in a single bit describe whole subcubes of observed changing edges.
The learner intersects their pins under each restriction of at most `g`
bits to obtain seeds. It checks all extensions by up to `2*g + 3` pins,
including both endpoints of the changing edge after each fixed bit is
flipped separately. A constant root ends the search immediately.

A stage may ask one bit directly or compare extra seed pins first.
On the first mismatch it keeps the old face and the failed answer.
On success it keeps the seed and up to `g` old pins of its choice.
Both cases still ask the selected bit. The table minimizes leaf occurrences
over at most `n` stages. When every face is present, direct tests attain
the same root minimum. Pruning repeated questions from any solution gives
a tree of depth at most `n` using available faces throughout.

## Bounds and counters

Suppose an exact comparison tree with `s` leaves asks no bit twice on a path.
For each occurrence of a bit, count the ancestors whose opposite subtree
also asks that bit. Write `h` for the largest count, using zero for constants.
A tree asking each bit at most `r >= 1` times in total has `h <= r - 1`.
Guesses start at zero and succeed by `h`. The winning guess need not identify
the smallest possible `h`. Real membership calls total at most `(n+1)*s`.
Time and output size are bounded by $(n+1)^{O(1+h)}$. The table can be large
even for small examples. There is no guarantee of minimum tree size.

The optional dictionary records `g` and `faces` for the winning trial,
and `queries`, `primes` and completed `flip_pairs` over the whole search.
The learner compares the unpruned leaf `cost` with the following `cap`
before copying any subtrees.

$$
(2n\,2^g+1) \sum_{a=0}^{\min(n,g+1)} {n\choose a}(n+1)^a .
$$

`leaves` counts the returned leaves after pruning. Four counters describe
stage occurrences before pruning. `comparisons` counts stages with extra
tests and `early_drops` counts stages with at least two, where a later
failure forgets earlier successes. `dropped` and `retained` count stages
that respectively discard or keep some old pins outside the seed on success.

## Finite checks

Run `python3 -B check_forget.py`. The [verifier](check_forget.py) checks all
199 increasing functions through four bits against 2,880 individual labels.
Of these, 193 finish at guess zero and six at guess one. The run uses 2,248
calls and discovers 990 primes across those functions.

Seven additional examples include the two disjoint pairs, a selector with
a shared guard, and seven-bit majority. Majority needs 70 leaves, so some
bit occurs more than seven times in every exact tree. The learner succeeds
at guess two with 70 leaves. On five-bit AND and the overlapping terms above,
a separate recurrence keeping every answer fails on the same guess-zero
tables even when it can group comparisons into one stage. This comparison
concerns those restricted tables. The checks also exercise partial coverage,
a tightened cap, separate flips, independent copies and a 1,200-test path.
