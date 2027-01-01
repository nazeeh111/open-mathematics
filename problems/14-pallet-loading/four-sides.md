# Interleaving four sides in a rectangle tiling

[Illustrated paper](four-sides.pdf) · [TeX](four-sides.tex) · [Source bundle](four-sides-arxiv.tar.gz) · [Papers by topic](PAPERS.md)

## Local solver

`cell_solver.py` depends only on the Python standard library. Its SHA-256
is `821573dca3fed7e6200ed57897969c2c99d60ad85cef504d296122c3abb8b4f8`.
The local result is Theorem 1.1 of the companion manuscript.

Call `Cell(a,b,W,H,sides,corners)` for coprime integers
`2 <= a < b`, `0 < W,H < a*b`. All measurements are integers.
The window in local coordinates is `[0,W) x [0,H)`.
There are no interior holes.

* `corners` gives four pairs `(width,height)` in southwest,
  southeast, northwest, northeast order, each extending inward
  from that corner. Dimensions are nonnegative, strictly below
  `b`, and fit within the window. A zero dimension leaves the
  other dimension charged along its side. Default to four zero pairs.
* `sides` gives left, right, bottom, top. On each side supply
  `None` for a wall (zero incident corners), or a pair of ordered
  lists of depths, one list for contacts of length `a` then one
  for length `b`. The lengths run upward on each vertical side and
  rightward on each horizontal side. The penetration depth of a
  contact lies between zero inclusive and the opposite tile length
  exclusive and does not exceed the window span perpendicular to
  the side. The contact lengths on a side, plus both incident
  corner lengths along the side, must add to the whole side length.
  A present pair of empty lists is distinct from a wall.
* All prescribed intrusions are separate objects. A tile meeting
  opposite exterior separators in an ambient construction must be
  accounted for just once, with any necessary rank identifications
  supplied separately. The global example here spaces separators
  more widely than a tile.

For the example of Figure 1 the input is

```python
from cell_solver import Cell, Formula, Impossible

sides = [((1,), (1,)), ((8,), (0,)), ((1,), (1,)), ((6,), (7,))]
corners = [(1,1), (8,1), (1,7), (8,7)]
m = Cell(9, 10, 28, 27, sides, corners)
z = m.F.solve({(1,0,0): 0, (3,0,0): 0})
tiles = m.placement(z)
assert len(tiles) == 5
```

Each key `(s,i,j)` of `m.F.keys` compares the zero-based short and
long contacts on side `s`. Value one means that short contact `i`
precedes long contact `j`, zero the reverse. For a horizontal
side, a short contact belongs to a tile of width `a`. For a
vertical side, it belongs to a tile of height `a`.

The set `m.F.bans` consists of frozensets of one or two
`(key,bit)` pairs forbidden jointly. To combine windows, create
`F = Formula()`, include the renamed keys in `F.keys` and use
`F.ban(*pairs)` for each renamed forbidden set, complementing bits
if needed. Use comparable key types throughout. An inconsistent
constant or test can raise `Impossible` (a subclass of `ValueError`)
already in the constructor. `F.solve(given=None)` returns a bit
dictionary satisfying all constraints and any supplied dictionary
of pins, or raises `Impossible`. For each window pull the dictionary
back to its local keys. `m.placement(z)` expects a satisfying order
and returns the unique interior tiles as local `(x,y,width,height)`
tuples. It checks the window physically. To see the prescribed
nonempty intrusions as separate rectangles, iterate `m.collars(z)`.

The local solver is intended for structurally valid Python objects.
Its runtime is polynomial in the explicit window area and input bit
length. It checks no geometric relationships outside the window.

## Board certificates

Theorem 1.2 gives the general bit bound. Corollary 1.3 explains the
cases covered after reduction. The code in `shuffle_cells.py`
implements the constructive branch for `13 <= a < b`, both coprime,
`W >= H >= a*b`, positive `n`, positive
`K = W*H - n*a*b` and `b <= 6*K`. The five arguments are positive
Python integers. They refer to the integral board after any preliminary
reductions. For smaller tile sides, the theorem uses the independent
phase-strand result. The Python functions here expose only the new
geometric branch. They do not normalize the input or lift a solution
to a preceding board.

* `encode(W,H,a,b,n,tiles,stats=None)` expects exactly `n` physical
  tile rectangles with integral coordinates. It returns a byte string.
* `decode(W,H,a,b,n,raw,stats=None)` accepts a byte string and returns
  a sorted list of physical tiles or `None` upon rejection. A failed
  word does not decide the board. An optional dictionary receives
  counts, including the unpadded bit length.
* `bound_bits(W,H,a,b,n)` gives the upper bound on data bits.
  Let `p=W//(a*b)`, `q=H//(a*b)` and `d=1+W.bit_length()`. Before
  allocating a numerical board, the reader checks that
  `2*d*(K+p*q) <= 8*len(raw)` and the byte count does not exceed
  `(bound_bits(W,H,a,b,n)+7)//8`. The data bits are most significant
  first within each byte. There are at most seven zero padding bits.

A certificate fixes the vacancy set and sufficient geometric data
to find a completion. The recovered packing can differ from the input
packing. Neither the comparison solver nor the board reader chooses
a canonical solution across all Python versions.

Run these tests in the problem directory with the adjacent [marked-line reader](marked_lines.py), [arithmetic reduction](waste_kernel.py) and [explicit tiler](stair_reader.py).

~~~sh
python3 -B audit_four_sides.py
python3 -B edge_audit.py
python3 -B pins.py
~~~

The [independent audit](audit_four_sides.py) compares a literal cell solver with the order formula. [Edge tests](edge_audit.py) vary the contact depths around a 28 by 27 window. [The algebra check](pins.py) enumerates the local relations used to replace product identities by binary tests. [The Lean guide](lean/cell-lean.md) separates formal results from experimental coverage.

```sh
python3 -B check_cell.py
python3 -B replay_cells.py
python3 -B check_cycles.py
```

Use Python 3.10 or later with assertions enabled. The local check
compares the Boolean formula with literal exact cover for every
order of each generated example. It tests small and wide windows,
mutated contacts, walls, zero extents, and the branch where a very
long binary tile side precludes an interior tile. The board replays
paint every physical rectangle independently using row masks.
They exercise separator vacancies, alternate orders with identical
words, malformed bytes, and adaptive subdivisions. The last program
also checks 100 short column segments with up to 554 short contacts,
and a two-period board where a dirty insertion needs a rank larger
than the reduced list length. The programs are explicit-area checks.
Their running time can be substantial on the larger examples.

## Building the paper

The archive contains one source with inline TikZ figures. Extract it in an empty directory and run the following command three times.

~~~sh
pdflatex -no-shell-escape -file-line-error -halt-on-error -interaction=nonstopmode four-sides.tex
~~~
