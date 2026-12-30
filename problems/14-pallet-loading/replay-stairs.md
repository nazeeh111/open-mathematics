# Staircase records and prescribed orientation counts

The source-only archive contains one file, `stair-records.tex`. It includes all diagrams and bibliography entries. The four companion Python files require Python 3.10 or later with assertions enabled. They use only the standard library. No network service or solver is required.

## Quick example

Run `python3 -B stair_records.py` for all five examples, or `python3 -B stair_records.py 3 6 5 1` to print a four-record construction where the divisibility test has a nonzero quotient.

```python
import stair_records as sr

d, g, q, e = 3, 3, 2, 1
I = sr.sharp(d, g, q, e)
records = sr.shortest(d, g, q, e)
assert I == (63, 37, 7, 10, 11, 21)
assert sr.check(I, records) and len(records) == 5
assert sum(R.count for R in records) == 11
assert sr.cut_limit(d, g, I.ell) == 10
assert sr.real_limit(d, g, I.ell) == 11
bits = sr.encode(records)
assert sr.decode(len(records), bits) == records

# The same total in two grids when the orientation counts can change.
other, simple = sr.two_grids(d, g, removed=g-q)
assert sr.check(other, simple) and len(simple) == 2
assert (other.k, other.ell) == (5, 27)
assert other.k+other.ell == I.k+I.ell
```

## Interface

A record has fields `vertical, count, rows, x, dx, y, cols, dc`. At index i the grid has corner `(x+i*dx, y+i*b)`, `cols+i*dc` columns and `rows` rows. Indices begin at zero. A horizontal tile is b wide, and a vertical tile is a wide. A grid has no spacing between tiles.

| Function | Result |
|---|---|
| `board(d,g)` | The original dimensions `(W,H,a,b)` for integers d at least three and g positive. |
| `sharp(d,g,q,e)` | The six-field `Instance(W,H,a,b,k,ell)` for a sharp split with `1 <= e <= min(q,d-2)` and `q < g`. |
| `shortest(d,g,q,e)` | A tuple of four or five records attaining both minima. |
| `grid(I,R,i)` | The grid at index i of record R, giving its corner, tile dimensions, columns and rows. |
| `check(I,records)` | A Boolean arithmetic test in the original units. It handles general positive boards with `0 < a < b`. It checks physical packing and both counts. |
| `encode(records)`, `decode(count,bits)` | Fields in the bit convention of Proposition 4.1. The number of records is supplied separately. Decoding checks syntax. Apply `check` to the result for semantic verification. |
| `optimal_count(d,g)` | The total optimum when the split can change. |
| `two_grids(d,g,removed=0)` | An instance and a two-grid packing at the optimum, or with the top row shortened by the indicated number of tiles. |
| `cut_limit(d,g,ell)`, `real_limit(d,g,ell)` | The largest possible horizontal count at vertical count ell, with full cuts and without a cutting restriction, respectively. The return value is −1 above vertical capacity. |
| `plan(d,g,k,ell,guillotine=False)` | A witness at any feasible split. At most eight records are needed. Setting `guillotine=True` requires full cuts and returns at most seven singleton grids. Infeasibility gives `None`, while the empty packing gives `()`. These are upper bounds. Use `shortest` for exact record minimality on the sharp subfamily. |

## Verification

Run these commands from the directory containing both the scripts and the paper source.

```sh
python3 -B stair_records.py
python3 -B audit_stair_records.py
python3 -B record_obstruction.py
python3 -B audit_cut_records.py
```

The optional staging command `bash replay.sh` runs the four commands in order and records `examples.log`, `records.log`, `obstruction.log` and `cuts.log`.

The layout audit independently expands grid rectangles at small sizes, checks counts and every pair of bounding rectangles, and tests every depicted packing tile by tile. It also compares the literal TikZ dimensions with the mathematical construction. The unit-cell test is exact for these integer-coordinate witnesses because any positive overlap between integer rectangles covers a whole cell. For the full-cut constructions, a separate recursive check looks for a sequence of complete horizontal or vertical cuts between grids.

The obstruction check enumerates the projected rows occupied by each possible record for the first three examples. Every admissible starting height is considered. The horizontal coordinate is discarded. The progression of column counts ranges over every positive sequence that fits the wall. For a singleton its unused increment is taken to be zero. Two pairs of records are combined using sums of encoded row vectors with enough bits to avoid carries. The remaining two records can be taken to have the same orientation in all three splits of the four slots. Their row widths must be multiples of the same integer. The normalized unused area is three cells in these examples, which bounds the possible residual vectors. Failure rules out every four-record packing. Success in this projected test alone does not establish a packing.

The full-cut audit starts from empty rectangles and individual tiles. At each integral first cut it tries all possible vertical counts allocated to the two children. It compares the resulting table with the formula. Any real dissection has an integral representative for these integer tile sizes. Replace each leaf by its actual tile dimensions or zero for waste. At each join use the sum of the required dimensions in the cut direction and their maximum in the other direction. The resulting dimensions are integral and do not increase. Padding gives a dissection in the original pallet.

Large instances are tested without expanding the grids. The three tests cover positive examples, exclusions and full-cut comparisons separately. The [paper](stair-records.pdf) proves the general statements. The [Lean guide](lean/README.md#staircase-records-and-prescribed-counts) states exactly which results are formalized.
