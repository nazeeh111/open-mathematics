# When does the partition bound give the true answer?

[Read the paper](sharp-profiles.pdf) · [LaTeX](sharp-profiles.tex) · [Source bundle](sharp-profiles-arxiv.tar.gz)

Isermann's partition bound `R` asks how many tiles are compatible with
average row and column counts. It can ignore conflicts between individual
positions. We keep its exact rational value after shortening each wall
to the longest fitting sum.

**Theorems 1.1 and 1.2.** If a fractional packing reaches `R`, an ordinary
packing reaches it too. One can check equality in polynomial bit time.
At equality we get direct access to an optimal layout. Otherwise, one
or two price inequalities certify that even the fractional optimum is
strictly smaller. For integral `R` this settles the request for `R` tiles.

The distinction matters for [TOPP 55](https://topp.openproblem.net/p55).
Even a strict loss can leave many smaller requests unresolved. In
particular, the result gives no general decision procedure for the
request obtained by rounding a nonintegral `R` down.

## One layout with two very large walls

Run the code from this directory with Python 3.10 or later. The readers
use the repository's `three.floor_hull` and the standard library.
Use the original four lengths and requested count throughout. Both
orientations are allowed.

```python
from sharp_profiles import analyze, decide
from profile_arrays import family, permutation, realize

W, H, a, b, n = family(3)
assert (W, H, a, b, n) == (64, 116, 13, 19, 30)
result = analyze(W, H, a, b)
assert result.sharp and result.value == n and result.split == (12, 18)
assert decide(W, H, a, b, n) is True
assert decide(W, H, a, b, n + 1) is False
assert result.packing.tile(n - 1) == (45, 103, 19, 13)
assert realize(result.packing, permutation((3, 2, 1))).gaps == (
    (38, 38, 7, 1), (19, 77, 7, 1)
)

W, H, a, b, n = family(1 << 4096)
plan = analyze(W, H, a, b).packing
assert plan.count == n and n.bit_length() == 8194
assert (W.bit_length(), H.bit_length()) == (8195, 8196)
x, y, w, h = plan.tile(n // 2)
assert (w, h) in ((a, b), (b, a))
assert 0 <= x <= W - w and 0 <= y <= H - h
```

A tile is an `(x, y, width, height)` tuple in original units. Indices run
from zero to `plan.count - 1`. Any initial segment gives a smaller
packing. `decide` returns `True` on a certified fit, `False` on a
certified exclusion, and `None` if these tests leave the question open.
The `split` records a maximizing pair for the relaxation. Different
splits may attain the same value in a tiling.

The last example uses an array of side `2**4096`. The reader uses floor
differences and binary search. It never lists the array. In contrast,
`realize` is for studying an **explicit** matrix on a small board. It
expects an `Array` returned by `analyze`. Read rows from bottom to top.
On the family in Example 5.2, one distinguished packet in each row
and column determines a permutation. Theorem 4.1 and Corollary 5.1
identify the allowed ones and the locations of the gaps.

## A short negative certificate

On a 13 by 14 board with 3 by 5 tiles, the profile maximum is 12.
Figure 4 places eleven tiles. Its two inequalities exclude twelve
without enumerating any placements.

```python
from fractions import Fraction
from profile_loss import excludes, strict_certificate, upper_bound
from sharp_profiles import analyze

board = (13, 14, 3, 5)
result = analyze(*board)
assert result.value == 12 and not result.sharp
hand = ((2, 3, 5, 3, 2), (3, 5, 1, 1, 0))
assert upper_bound(*board, hand) == Fraction(274, 23)
assert excludes(*board, 12, hand)
generated = strict_certificate(*board)
assert upper_bound(*board, generated) == Fraction(167, 14)
assert excludes(*board, 12, generated)
assert not excludes(*board, 11, generated)
```

Each tuple `(q, p, r, s, mode)` prices the two widths by `q, p` and
their corresponding heights by `r, s`. Mode zero uses the product of
the two capacities. Modes one and two apply the residue correction
from equation (15) with moduli `q, s` and `p, r`, respectively.
`upper_bound` recomputes capacities from the original input and
combines the tests. It needs neither the maximizing counts nor the
algorithm that selected the prices. `strict_certificate` returns
`None` when equality holds.

## Replay and scope

```sh
python3 -B profile_arrays.py
python3 -B audit_profile_lp.py
python3 -B audit_profile_arrays.py
python3 -B audit_profile_loss.py
```

| Check | What was compared |
| --- | --- |
| [Placement LP](audit_profile_lp.py) | Exact primal and dual certificates on 739 boards with 6,956 candidate placements in total. The separate profile calculation enumerates all fitting sums. |
| [Array geometry](audit_profile_arrays.py) | Direct overlap tests on 4,232 binary matrices, all 46,232 permutations of orders two through eight, and unrestricted integer placements at optimum on three small boards. |
| [Strict loss](audit_profile_loss.py) | 4,604 boards and 1,693 strict certificates. These include 666 single tests and 1,027 pairs. Separate checks cover malformed inputs and large binary dimensions. |

The Lean 4.19.0 modules use the original real-coordinate predicate
`PalletLoading.RealPacks`. Run the following commands in the pinned
Lean project.

```sh
cd lean
lake build PartitionBound PartitionExamples PartitionReader PartitionWitness
```

- [PartitionBound](lean/PartitionBound.lean) proves the ordinary upper
  bound from two opposed prices and the exact count for admissible
  packet data. It regroups packets by a common divisor and uses the
  existing square cyclic construction.
- [PartitionReader](lean/PartitionReader.lean) checks an eight-integer
  plan on the original lengths, including compaction and both choices
  of the first orientation. Any Boolean answer it returns is proved
  correct. Its large example evaluates the reader at `h = 2^4096`.
- [PartitionExamples](lean/PartitionExamples.lean) proves the exact
  decision for every member of Example 5.2 and its common rescalings
  with residual wall strips. It also proves the exact value eleven in
  Example 6.2 by checking the individual placements and upper bound.
- [PartitionWitness](lean/PartitionWitness.lean) verifies the residue
  correction and weighted combination of two inequalities for ordinary
  packings. It checks both certificates above via Euclidean capacities.
  Its six fields replace the Python mode by the two moduli, using
  `1, 1` for mode zero.

The checked declarations use only standard Lean axioms. The arguments
about fractional equality, the sufficiency of the finite list of test
directions, the classification of all optimal layouts, and bit complexity
are in the paper. The formalization does not certify the Python programs.

## Build the paper

Extract [the archive](sharp-profiles-arxiv.tar.gz) into an empty
directory. Its single source includes the five TikZ diagrams and
bibliography. With a standard TeX Live installation, run the following
commands there.

```sh
for pass in 1 2 3
do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode sharp-profiles.tex
done
```

The posted PDF was built from the extracted source and checked visually
on all 17 pages. The manuscript records the contributions of Nazeeh
Abdul-Hadi and OpenAI Codex.
