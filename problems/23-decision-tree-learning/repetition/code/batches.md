# Two learners using adaptive batches

[batches.py](batches.py) needs Python 3.10 or later and only the standard
library. The oracle takes an integer word between zero and `2**n - 1` and
returns a bit. Its function must be increasing in each input bit.

```python
from fractions import Fraction
from batches import best_batch, learn_average, learn_exact, pivots

def gate(x):
    return int(bool(x & 8) and (x & 7).bit_count() >= 2)

approx = learn_average(4, gate, s=7, q=2, epsilon=Fraction(1, 4))
exact = learn_exact(4, gate, D=4, b=1)
assert approx.leaves == exact.leaves == 7
print(exact.tree)

pairs = pivots(approx.primes)
print(best_batch(pairs, 1).tree)                 # (8, 0, 6)
print(best_batch(pairs, 1, weighted=True).tree)  # (1, 24, 32)
```

The learned `tree` has leaves 0 and 1. At `(bit, low, high)` take `high` if
`x & bit` is nonzero. Every occurrence is written separately. The result
reports `leaves`, `depth`, actual membership `queries` and cached `primes`
as pairs of a label and a mask. A positive prime needs ones on its mask
and a negative prime needs zeros. Both are minimal. The counts `batches` and
`states` cover the final pass. The fraction `marked_mass` measures faces
that still have pairs when the batch budget expires.

## Promises and cost

All bounds allow polynomial cost in the bit lengths of the numerical inputs.
The approximate learner needs a separate bound `s` on the number of leaves.
The stopping count `q` alone does not supply that bound.

Take one hidden exact tree with at most $s$ leaves and fresh tests on each
path. A pivotal pair consists of two opposite primes with a single shared
bit. Fix their other requirements and stop any path just before testing
that bit. The number of different stopping nodes for a pair is at most
$q$. A path makes at most $b$ earlier tests outside the two masks. A bound
of $r$ occurrences of each bit in the entire tree permits $q=r$ and
$b=r-1$. Each learner needs only its own listed bounds.

* `learn_average` achieves uniform error at most $\epsilon$, for
  $0<\epsilon<1$, in time
  $2^{O(\log^2(2q))}\operatorname{poly}(n+1,s,1/\epsilon)$. With
  $a=\lceil\log_2(4\min(q,s))\rceil$ it allows
  $B=\lceil\log_2(4s^2/\epsilon)/a\rceil$ batches of depth $2a$.
  Only pairs with **both** prime lengths at most
  $2aB+\lceil\log_2(128s^2/\epsilon)\rceil$ need the $q$ bound.
* `learn_exact` takes a depth bound $D$ and the bound $b$. It uses all
  pivotal pairs and takes $2^{O(D+(b+1)^2)}\operatorname{poly}(n+1)$ time.
  The zero-dimensional cube needs a single query.

Each uncovered lookup inserts a new prime and restarts. At most $(n+1)s$
queries suffice. The output can have more than $s$ leaves. Neither
procedure verifies the hidden tree promises.

## What the two scores measure

`pivots(primes, limit)` keeps singleton overlaps after the optional length
cutoff. Pass the residual pairs and a test budget to `best_batch(pairs, depth)`.
Use the keyword `weighted=True` to switch from mean count to maximum weight.
`allowed_bits` retains bits whose share of the starting count or weight
is at least `delta` (default zero). The filter stays fixed throughout a batch. Equal
residual pairs keep their multiplicity. A batch tree has **costs** at its
leaves. A surviving pair with $w$ free bits in the union of its masks
weighs $2^w$.

The example asks whether bit 8 is set and at least two of bits 1, 2 and 4
are set. Nine pivotal pairs have total weight 120. For a single question
the preferred root changes with the objective.

| First test | Counts on low and high | Mean count | Weights on low and high | Maximum weight |
|---|---|---:|---|---:|
| 8 | 0, 6 | 3 | 0, 48 | 48 |
| 1, 2 or 4 | 3, 5 | 4 | 24, 32 | 32 |

The optimizer tries the most frequent pivot first. It can stop once it
attains a lower bound. For each constant answer, count the most pairs
that one allowed question can eliminate with that answer. Write $h$ for
the smaller of the two maxima. Starting with $m$ survivors and $t$ tests
left, always giving that answer preserves at least $m-t h$ pairs on one
path. This bounds the mean multiplied by $2^t$ from below. For the
maximum, multiply the count bound by the minimum possible surviving
weight. Each union loses at most one bit per test and retains its pivot.

## Empty faces and checks

Equal values at the two corners certify a constant. Otherwise the exact
learner walks between them to expose a changing edge. The mean learner
can also certify a label when compatible rows with disjoint free masks
cover all but $\epsilon/2$ of the face. Independence makes the uncovered
fraction the product of their individual failure probabilities.

The fallback checks paired edge endpoints and takes a majority with
$\tau=\epsilon/(128s^2)$.
`discrepancy_words(free, tau)` streams a multiset on the given free bits.
For $k$ bits it uses the least power of two $Q\ge(k+1)/\tau$. When
$2^k\le Q^2$, scanning the entire face once also covers all edges.
Otherwise it enumerates all field pairs $u,v$ and takes the constant
coefficients of $vu^i$ for $0\le i<k$. Each nonempty parity is balanced
over $v$ except at the roots of a nonzero polynomial in $u$ of degree
at most $k-1$. The resulting bias bound $(k-1)/Q$ also bounds subcube
discrepancy since the absolute parity coefficients of a subcube indicator
sum to one. These polynomial-size samples can still be very large.

Run `python3 -B check_batches.py`. The [checks](check_batches.py) cover
both learners on all 199 increasing targets through four bits, 5,760
predictions and 3,582 independently enumerated batch optima on those
targets. Larger cases include a 25-bit OR with one approximation error,
a 96-bit AND with a discarded long prime, a 257-bit incidence filter
and all 59,049 subcubes of a ten-bit field sample.
