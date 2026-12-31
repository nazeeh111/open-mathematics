# Several vacancy residues in pallet loading

[Paper](several-residues.pdf) · [LaTeX](several-residues.tex) · [Source archive](several-residues-arxiv.tar.gz)

The paper treats a rectangular pallet at simultaneous equality in the two positive modular bounds, with either tile orientation allowed. The inputs in the examples are reduced and ordered. See Theorem 2.1 for the precise scope and Section 7 for ties.

Let $G$ count the permitted column classes modulo the first tile dimension and $J$ the row classes modulo the second. The decision parameters are their maximum, the representation counts of the two walls, and the largest reciprocal distance in equation (2). Only common divisors of $G,J$ smaller than their maximum enter that equation. For example, when $G=J=2$, the inverse fraction may approach one half as closely as desired at bounded parameters. The number of vacancies can then grow exponentially in the binary input length.

Section 8 also treats a prescribed table of vacancy counts by these two different moduli. It computes the forced grid counts up to one common integer. Nonnegative counts alone do not guarantee packability.

## Run the reader

Use Python 3.10 or newer with the standard library. The reader checks a supplied certificate. The finite-dimensional search argument in the paper is mathematical.

```python
from several_residues import Box, Certificate, Problem, forced_matrix

board = Problem.tight(113, 122, 22, 25)
record = Box(0, 0, 0, 3, 0, 3, 5)
joint = [[4]*3 for _ in range(3)]
packing = Certificate(board, [record], horizontal=5, mixed=joint)
assert board.n == 25
assert packing.tile(0) == (0, 0, 25, 22)
assert packing.tile(4) == (88, 100, 25, 22)
assert packing.residue_count(1, 1) == 4
counts, base, cap = forced_matrix(board, joint)
assert (base, cap) == (5, 0)
```

The constructor arguments for a box are its anchor coordinates, left and right labels, bottom and top labels and weight. A weight above one specifies an increasing diagonal. The two label increments must then have the same sign. Tile ranks start at zero. A result gives physical lower left coordinates followed by width and height. The optional horizontal total counts tiles of width $b$.

For the opening example the first index of the mixed table corresponds to column classes $5,6$ modulo seven. The second index corresponds to row classes $1,0$ modulo nine. A two-by-two vacant square would occupy all four entries and so cannot preserve the table in this example.

```python
from several_residues import Box, Certificate, Problem, forced_matrix

board = Problem.tight(166, 164, 7, 9)
rows = [(0, 1), (0, 2), (1, 3), (2, 4), (3, 5), (4, 5)]
records = []
for y, row in enumerate(rows):
    for i, x in enumerate(row):
        j = sum(x in previous for previous in rows[:y])
        records.append(Box(4*x, 3*y, 2-i, 1-i, 2-j, 1-j))
table = [[0, 4], [4, 0]]
packing = Certificate(board, records, horizontal=144, mixed=table)
assert board.n == 432
assert forced_matrix(board, table) == ([[0, 0, 0], [0, 1, 5], [0, 5, 1]], 144, 4)
```

The last number returned by `forced_matrix` is the area limit on the common increment. Realizability of the other increments has not been assumed. The method takes a full table and is polynomial in that table's length. The single-entry query `residue_count` does not enumerate the table.

## Reproduce the checks

Run both commands in the directory containing the three Python files.

```sh
python3 -B verify_several_residues.py
python3 -B audit_several_cycles.py
```

The first program expands small packings directly into bit masks of occupied unit cells. It checks every tile orientation, coordinate, overlap, count and vacancy against the mixed table and the computed matrix. It checks the successor arithmetic against sorted lists and the small-jump lemma against bounded parameters. The second program tests simultaneous transfers and changes of the common matrix increment.

| Check | Observations |
|---|---:|
| Single-packet boards | 200, including 40 with unequal jumps |
| Tiles and vacancies on these boards | 12,840 and 6,720 |
| Degree-two arrays of orders 3 to 5 | 2,136 |
| Valid and overlapping arrays | 1,290 and 846 |
| Tile ranks in the valid arrays | 377,208 |
| Valid arrays with a nonuniform mixed table | 1,228 |
| Successor comparisons | 336,184 |
| Parameter tests for small steps | 38,834 |
| Legal and blocked permutation deletions | 1,392 and 26 |
| Four-list cycles | 36 pairs of packings, 520,992 tiles |
| Full-period squares with both choices | 40 pairs |
| Large-instance checks | 704 ranks on 16 boards, up to a 693-bit count |

The finite checks cover the implementation and examples. The proof supplies the claims for arbitrary lengths. Repeated small steps within a single gap remain outside the general shortening argument when a common divisor has an exceptionally close modular return.

## Rebuild the paper

Extract `several-residues-arxiv.tar.gz` into an empty directory. Its sole member is `several-residues.tex`, containing all four vector figures and the bibliography. Run this command three times with an installation of pdfLaTeX that provides the packages listed in the preamble.

```sh
pdflatex -no-shell-escape -file-line-error -halt-on-error -interaction=nonstopmode several-residues.tex
```

## Reference versions

The sources used for comparison at [revision 3ceb0c55](https://github.com/nazeeh111/open-mathematics/tree/3ceb0c55fc7a61294c276c206036ebb9c7f8df00/problems/14-pallet-loading) have the following SHA-256 digests. The first item is the companion paper on whose single-transition transfer argument Section 6 builds.

| Source | SHA-256 |
|---|---|
| `diagonal-packets.tex` | `77933462af1f9fe07fbecb7f86b028cf23b7a1bf3509600dfa91118a809e9a26` |
| `fixed-side.tex` | `7bf3b4a555698720076fcb1e0cb3e394bb79d3423d005cbbc1c367e5c4d88ec3` |
| `tight-corners.tex` | `ba0dc0ead505acc7e46f14bd291f6afaa0c6e59d1bbdcaefbf8a4fa33315d33a` |
| `one-hole-splits.tex` | `1144bcf8cc55c9613ca9dbee4ad4862a3a3a33ed63bc8a55ef06b4111438d619` |
| `prescribed-holes.tex` | `e3eebae7862f4cd39a8bbf3e7dfc395ec8be74112342b70a6745f12048277705` |
| `inverse-areas.tex` | `89a0f69279ae83266c6c086d30e94252ebb3e626d0249bc419648fb2b4006d75` |
