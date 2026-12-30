# Forced residue positions in pallet loading

The sample board has maximum **2,258,328,796,832**. The requested next tile cannot fit. The proof applies to real translations and independent quarter turns. Theorem 2.1 proves a bound for a variable family and an exact optimum for its long boards. Theorem 1.1 gives exact answers under a different size condition. The unrestricted five-input problem remains open.

## Check the example

Use Python 3.10 or newer, with assertions enabled, from this directory. The first two commands return NO and YES, respectively. Their optimum field is the same.

```sh
python3 -B central_hits.py 2860598462502 411563 19 27438 2258328796833
python3 -B central_hits.py 2860598462502 411563 19 27438 2258328796832
python3 -B audit_central_hits.py --standalone
python3 -B audit_central_figures.py
```

The JSON file [board-26.json](board-26.json) stores the original five fields and the 26 grids for one fewer tile. Each grid has six integer fields in order, left coordinate, bottom coordinate, tile width, tile height, columns and rows. The audit checks containment, orientation, disjoint rectangular extents and total count against the regenerated grids. It also checks the area remainder and both decisions. The article proves the exclusion of the higher count. These finite computations alone would establish only the lower bound on the optimum.

## Reader

The following functions are in [central_hits.py](central_hits.py). Arguments are positive Python integers, with each pair in either order. The reader divides by the common tile divisor and floors the scaled walls. A Plan uses these normalized dimensions, possibly transposed, and records the chosen order.

- `decide(A, B, x, y, n)` returns `False` if the bound excludes the request, `True` for a certified packing, or `None` when the test does not settle the request. Invalid fields raise `ValueError`.
- `bounds(A, B, x, y)` returns a Plan or `None`. For a Plan, `upper` is an upper bound and `exact` says whether this method certifies equality. Arithmetic uses integers, including the two inequalities obtained by clearing positive denominators in equation (6). The local variable T in the source is the numerator of the paper's T over the denominator τ.
- `verify(A, B, x, y, n, plan)` accepts an affirmative certificate by recomputing the canonical parameter record and checking the exact range and count.
- `grids26(A, B, x, y)` produces Theorem 1.1 in normalized units, in the original order of walls. Multiply the first four entries in each grid by the common tile divisor to recover original lengths.
- `long_schedule(A, B, x, y)` gives indexed access under (8) using the existing interval construction. This optional call needs `gap_schedule.py` and its project dependencies on the Python path.

The function interface handles binary-sized integers. Python installations with a decimal conversion limit can restrict the command-line wrapper on extremely long decimal arguments. Use the integer functions for these.

## Full audit

With the preceding interval paper's program files in this directory or on `PYTHONPATH`, also run

```sh
python3 -B audit_central_hits.py
```

It compares against the existing gap reader and exercises individual indexed grids on large boards. The source contains fixed seeds. The smaller independent script reads the TeX geometry, label intervals, cycle and count table and checks the examples. Neither script is needed to read the proof.

## Build

The [archive](central-hits-arxiv.tar.gz) contains only [central-hits.tex](central-hits.tex). All three diagrams are vector drawings included in the source. The [PDF](central-hits.pdf) is built after extracting that exact archive into an empty directory.

```sh
bash build.sh --render
```

This requires pdfLaTeX, a Python interpreter with pypdf, and pdftoppm for the optional render step. The script checks that the extracted source is identical, runs three passes without shell escape, and checks layout diagnostics, labels, citations, hyperlinks and embedded fonts. All scratch output stays in `tmp`. Run the hash check on the distributed copies before any local rebuild, which can produce different PDF bytes under another TeX installation.

```sh
shasum -a 256 -c SHA256SUMS
```
