# Joining two openings in a strip tiled by rectangles

[Read the paper](single-spare.pdf) · [LaTeX](single-spare.tex) · [One-file source archive](single-spare-arxiv.tar.gz)

Figure 1 shows a strip tiled with 3 × 4 rectangles. The two ends leave an opening of height 12 in different places. A single short row would have to wait until cut 16 to pass both taller rows. A second copy of the short row during part of the passage makes width 12 work.

Theorem 1.1 gives an arithmetic test for two specified end orders. Corollary 1.2 gives a formula with at most two literals per clause when the two opening ranks are fixed and the orders are free. Section 6 gives an example where allowing the opening ranks to vary destroys that property.

## Try the first figure

The five Python files run together on Python 3.10 or later, using only the standard library.

```sh
python3 -B single_spare.py
python3 -B audit_single_spare.py
```

The first command checks the pictured order, finds a possible pair of orders, prints three cross sections and solves a longer example without drawing it. The second is the more extensive finite comparison described in the paper.

```python
from single_spare import accepts, solve, rows

data = 3, 4, (0,), (1, 2), (0, 1), (1, 1), 12
print(accepts(*data, (2,), (0,)))
print(solve(*data))
for column in rows(*data, (2,), (0,))[::4]:
    print(column)
```

The parameters, in order, are the coprime sides `a,b` with `2 <= a < b`, the A and B phase lists, the left and right opening ranks, and the duration `D >= 0`. Give phases as nonnegative residues relative to the first cut. In the paper the first letter has rank 1. Python uses index 0.

* A has width `b`, height `a` and phase modulo `b`. B has width `a`, height `b` and phase modulo `a`.
* Each list runs from bottom to top and must be shorter than its modulus. The channel height is `a*b + a*len(A) + b*len(B)`.
* An opening rank is a pair giving the numbers of A and B contacts below that opening. It is fixed before solving.
* A shuffle gives, for each A in order, the number of Bs below it. For the figure, `(2,)` puts both Bs below the single A on the left and `(0,)` puts them above it on the right.
* In a physical column word an A of phase p is written as `p`. A B of phase q is written as `~q`, equal to `-1-q`. The physical coordinates of an occurrence of width w and phase c in column x begin at `x - (x-c) % w`. Its vertical position follows by adding the heights below it, including an exterior opening if present.

## Choose a reader

[`single_spare.py`](single_spare.py) supplies `accepts` and `solve` for binary lengths. Both use [`criterion.py`](criterion.py). A successful `solve` returns two shuffles. It returns `None` when no shuffles work. To inspect the formula, call `clauses(Checks(*data))` and iterate over the signed literals. The docstring gives the variable numbering. The wrapper includes the ordering and rank clauses as well as the arithmetic tests.

`rows` expands all D physical columns for a given compatible pair, checking each cut including both exteriors. It returns `None` if the pair fails. Reserve this function for numerical boards. It dispatches to [`comparable_rows.py`](comparable_rows.py) when both opening ranks move weakly in the same direction and [`opposed_rows.py`](opposed_rows.py) when they move in strictly opposite directions. At D = 0 an empty list is a successful direct join.

Both constructions can instead return a compressed result.

```python
from single_spare import spans
data = 3, 4, (0,), (1, 2), (0, 1), (1, 1), 12
for span in spans(*data, (2,), (0,)):
    print(span)
```

A span covers columns from `lo` up to but excluding `hi`. Read its `bottom` word, then `copies` occurrences of `label`, then its `top` word. Multiplicities and interval endpoints are binary integers. Keep the counts compressed for large instances.

## Verification and scope

[A second replay](audit_comparable.py) tests the comparable construction on 48,924 small requests and 94,372 requests with longer lists, comparing it with the arithmetic conditions and checking the physical transitions. One hundred large examples use an 8,195-bit width. The [opposed-order audit](audit_opposed_rows.py) and [compressed span audit](audit_opposed_spans.py) test shifts in opposite directions.

[Lean](lean/ClockBarrierCheck.lean) verifies the delay implication for a supplied movement table. [The movement audit](audit_clock_barrier.py) checks such tables on actual passages. The extraction of the table and the existence of the physical filling are proved in the paper.

~~~sh
python3 -B audit_comparable.py
python3 -B audit_opposed_rows.py
python3 -B audit_opposed_spans.py
python3 -B audit_clock_barrier.py
~~~

[`audit_single_spare.py`](audit_single_spare.py) independently fills every gap at every cut by all possible compositions of its height. It compares complete endpoint relations with the arithmetic clauses and checks the satisfiability reader. It examines 1,307,471 pairs of shuffles in 43,847 relations, including direct joins. Of these pairs 468,016 are compatible. It also checks a sample of 704 constructed passages, the opening figure, the varying-rank obstruction and a large binary example.

All results here concern a full strip with the stated one-period openings. They do not establish a general bound on certificate length for arbitrary pallet loading.
