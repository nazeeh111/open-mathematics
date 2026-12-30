# Replaying the shifting staircase

The paper *A shifting staircase for pallet loading* studies the arithmetic family in equations (1)–(5). The positive certificate gives tile coordinates in the original units. The algorithm makes no claim about arbitrary pallet inputs.

## Running the reader

Use Python 3.10 or newer with assertions enabled. Run from the pallet-loading directory containing `flexible_layers.py`, `layer_extension.py`, `crossing_times.py`, `reflected_crossings.py` and `thin.py`. The latter four modules are shared companions. No external Python packages are needed for the geometry or audit.

```sh
python3 -B - <<'PY'
import flexible_layers as pack

args = (133268927, 1752520, 11234, 11155, 1863751)
record = pack.decide(*args)
assert pack.verify(*args, record)
assert len(record.panels[0].boxes) == 250
assert record.tile(1) == (0, 0, 11234, 11155)
assert record.tile(args[-1]) == (133257693, 1741365, 11234, 11155)
print(record.tile(1), record.tile(args[-1]))

gap = (2340177221170016, 6627527372, 46673041, 46672691, 7119858092)
assert pack.decide(*gap) is None
PY
python3 -B audit_flexible_layers.py
```

The arguments are the two pallet sides, the two tile sides and the requested count. A positive record supports `record.tile(i)` for indices from 1 to the requested count, returning the lower left corner, width and height. Run `verify` on a supplied record first. `False` proves exclusion. `None` leaves the problem undecided. With `fractional=True` exclusions must also rule out fractional weight. The reader uses the general crossing-time tests outside the 250-box construction when the relevant family is recognized.

## What the audit checks

The audit reconstructs 20 toggle rules, 52 digit strings and 936 cells from the TeX source. It compares 250 symbolic widths and 1,241 adjacent pairs, including the 28 runs selected for expansion. The physical checks use 18 layouts, compare 560,250 box pairs and verify the unions of grids and gaps on 448 staircases by signed corner counts. They also check 73,346 boundary tile readings within staircase grids, 9,000 box boundary readings and 160 scaled or transposed tile readings. The largest tested count has 4,127 bits.

For odd remainder parameters with 0 ≤ m ≤ 12 and 1 ≤ d ≤ 19, the audit scans all allowed denominators. It finds 130 pairs satisfying the divisibility criterion and 611 pairs admitting a gap between the two earlier tests. It realizes an actual input for each gap pair, including 66 where the auxiliary residue vanishes. A gap input gives no conclusion about the existence of a packing. The tests supplement the proofs of Theorem 2.1 and Proposition 7.1.

## Rebuilding the paper

The source archive contains only `flexible-layers.tex`. All diagrams and references are in this file. In a fresh directory, with a TeX Live installation including AMS LaTeX, Latin Modern, TikZ, mathtools, booktabs, microtype, placeins and hyperref, use the following commands.

```sh
tar xzf flexible-layers-arxiv.tar.gz
export SOURCE_DATE_EPOCH=1798588800 FORCE_SOURCE_DATE=1
for pass in 1 2 3; do
  pdflatex -no-shell-escape -file-line-error -halt-on-error -interaction=nonstopmode flexible-layers.tex
done
```

Two separate extractions with pdfTeX 1.40.29 gave identical source, PDF and page renderings. Different versions of TeX or its fonts may change the PDF bytes.

