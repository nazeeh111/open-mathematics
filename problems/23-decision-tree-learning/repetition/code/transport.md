# Exact finite checks for the nested list bound

Run `python3 -B check_transport.py` in this directory with Python 3.10 or newer.
The script uses only the standard library. It checks the transport,
inverse-mean inequality and both list bounds in Section 5. It enumerates
finite instances. The proof of the general theorem is separate.

## Two coordinates

Use masks 0, 1, 2, 3 for the empty set, `{a}`, `{c}`, `{a,c}`, respectively.
The following example is runnable from this directory.

```python
from fractions import Fraction as F
from check_transport import check_lists, deterministic, list_weights, project

q, flow = project((0, 6, 1, 4))
print(tuple(map(str, q)))

first = deterministic((0, 1, 0, 1))
after_zero = deterministic((0, 0, 1, 1))
after_one = deterministic((0, 0, 1, 0))
tables = (first, after_zero, after_one)
print(check_lists(tables, (F(1, 2), F(1, 2))))
print(tuple(map(str, list_weights(tables))))
```

`project(mu)` returns output masses and a matrix. Entry `flow[A][T]` is the
mass sent from mask A to mask T. The final row shows the returned vector q.

| Source | Before | To 0 | To 1 | To 2 | To 3 |
|---|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 | 0 | 0 |
| 1 | 6 | 3 | 3 | 0 | 0 |
| 2 | 1 | 0 | 0 | 1 | 0 |
| 3 | 4 | 0 | 0 | 3/2 | 5/2 |
| **After** | **11 total** | **3** | **3** | **5/2** | **5/2** |

The candidate comes from repeatedly pooling a downward closed family
of largest average mass. A separate flow computation must realize it.
The checker verifies both margins, nonnegativity and every allowed transfer.
Each sender uses only subsets with minimum output mass. Thus any feasible
output r has a nonnegative inner product of q with r − q. Expanding the
squared norm of r proves optimality. The script also checks the projection
inequality on every downward closed family.
The lattice figure in the proof is checked too. The input (16, 0, 0, 12)
balances to (16, 4, 4, 4). Tripling just the upper layer gives input
(0, 0, 0, 36), which balances to (9, 9, 9, 9).

## Reading two symbols

`check_lists((first, after_zero, after_one), thresholds)` accepts one initial
table and one continuation table per first symbol. Row x contains the two
nonnegative symbol probabilities at mask x, with sum at most one.
`deterministic(labels)` puts all mass on the specified label at each mask.
Each threshold p is a probability in (0, 1]. Its step cost is log₂(1/p)
bits. Use integers or `Fraction` throughout.

The return value contains one tuple `(j, k, S1, S2)` per feasible list,
using the first nested witness pair in mask order. The first witness can
depend on both symbols.

| List | First set | Second set |
|---|---|---|
| 00 | ∅ | ∅ |
| 01 | {c} | {c} |
| 10 | {a} | ∅ |
| 11 | {a,c} | {c} |

Changing only the first labels to `(0, 1, 0, 0)` removes list 11. Its first
witness would have to be {a} and its second {c}, which cannot be nested.

## The inverse mean on list 11

Choose one of the four lists uniformly. At the first step of 11, the
symbol is 1 and the free set S is {a,c}. Draw X uniformly from the subsets
of S, then add each missing coordinate independently with probability 1/2
to get Y. The arrows below carry joint probabilities for one coordinate.

```text
X absent  ── 1/4 ──▶ Y absent
X absent  ── 1/4 ──▶ Y present
X present ── 1/2 ──▶ Y present
```

Reading backwards, a coordinate of Y lies in X with probability 2/3.
Write q for the balanced masses of the first free set and observation,
q¹ for those conditional on first symbol 1 and z = 1/2 for that symbol's
probability. At destination S, let g(y) = q(y,S) / (z q¹(y,S)).

| Mask | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| g at that Y | 2 | 1 | 2 | 1 |
| Mean of g(Y) given that X | 3/2 | 1 | 3/2 | 1 |

Adding coordinate `a` halves g. The reciprocals of the four means average
to 5/6. The inverse-mean bound in this case is (5/6)⁴ ≤ 1/2. The fair
symbol average α is 1/2. The reverse-sampling average c₁(y) is 2/3 when
`a` belongs to y and zero otherwise, so c₁(Y)g(Y) has expectation 1/2.
The row inequality in bits reads 2 log₂(1/2) + 1/4 ≤ log₂(1/2).

For every supported symbol and witness, the script checks the row inequality.
It sums the charges along the conditional transports and checks their total
is at most one. This bounds symbol entropy by the drop in potential plus
twice the expected cost log₂(1/α). Across the two steps, thresholds p and r
therefore allow at most 2<sup>3b</sup> / (pr)² lists on b coordinates.

## Weighted lists

`list_weights(tables)` maximizes over all nested pairs separately for
each word, without thresholds. A pair gets the square of the product of
its two fair symbol averages, divided by 8 for every coordinate missing
from its second set. The example returns (1/16, 1/16, 9/64, 1/64) in
order 00, 01, 10, 11. Their sum is 9/32.

For a positive total the checker repeats the entropy argument with list
probabilities proportional to these maxima. The final potential contributes
at least three bits per remaining coordinate in expectation. This gives
the bound of one on the sum. The all-zero case is checked directly.

## Coverage and limits

| Check | Complete finite inputs |
|---|---|
| Transport | 349 vectors with entries 0, 1, 2 on 0–2 bits and 0, 1 on 3 bits. All 7,899 ordered comparable pairs and 939 coordinate splits. |
| Shrinking | 3,830 multisets of three nested pairs on 0–3 bits. Each occurrence has weight 1/3. |
| Inverse means | All 2,126 arrays on 0–3 bits with entries 1, 2, 4 satisfying the ratio condition. In 1,929 arrays some addition halves g. |
| Counting | 131,328 two-step instances, including 29,049 empty families and 187,024 feasible lists counted across instances. |
| Weighted bound | All 4,168 triples of deterministic binary tables on 0–2 bits. There are 14,552 positive maxima and 88 triples with sum one. |
| Increasing tables | All 199 increasing Boolean functions f on 0–4 bits. Use f first, then f after 0 and its dual after 1. Both thresholds are 1/2. |

The counting sweep uses all triples of deterministic binary tables on two
bits. On zero or one bit it also allows empty and evenly split rows.
Each threshold ranges over all positive attainable averages, in halves on
zero bits and quarters otherwise. Repeated conditional laws are cached.
The dual outputs one minus f on the complemented input.

Every logarithmic comparison clears rational weights in sums
of logarithms, then compares integer products exactly. The checker stops
if the combined size estimate exceeds 16 million bits. Use small
denominators. The three public entry points accept at most four coordinates.

For N masks and M downward closed families, pooling scans at most N rounds
of M families of size at most N. The residual flow matrix has side 2N + 2.
One potential uses N transports. With R row choices and d thresholds the
counting sweep has R<sup>3N</sup> d² instances. A weighted maximum scans
3<sup>b</sup> nested pairs per list. This checker treats binary lists of
length two and picks the first witness in mask order when several qualify.
It performs no tree learning or membership queries.
