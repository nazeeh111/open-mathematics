# Inverse intervals and perimeter bounds in pallet loading

[Article](inverse-intervals.pdf) · [TeX](inverse-intervals.tex) · [Source archive](inverse-intervals-arxiv.tar.gz) · [Reader](inverse_intervals.py)

On an 86 by 57 pallet, 140 tiles of size 5 by 7 leave two unit cells empty. A change of lengths turns 25 grids in that packing into 25 grids of 11 by 7 tiles on a 177 by 134 pallet. The new packing contains 308 tiles. Two vertical edges at abscissae 21 and 30 move to 56 and 44. Even though their order reverses, the pieces still fit.

## Result

Divide the dimensions by the greatest common divisor of the tile sides and round the pallet walls down. In ordered reduced units let W and H be the walls, a and b the coprime tile lengths, and t the leftover area at the area bound. Suppose both walls have nonnegative integral representations by the tile lengths. Write p and q for the numbers of representations minus one. Take signs σ and τ independently.

~~~text
1 ≤ t < min(a,b) − 1
(W,H) congruent to  σ(1,t) modulo a
(W,H) congruent to −τ(t,1) modulo b
U = least nonnegative inverse of b modulo a
Z = (bU−1)/a,    E = 2U−a,    D = 2Z−b
0 < t|E| < a,    0 < t|D| < b
~~~

Theorem 1.1 proves that attainment of the area bound and the least number of grids depend only on t, p, q, σ, τ and the sign of E. An explicit list of rectangular grids transfers within one interval in polynomial bit time in the input and list lengths. Only the grid sides have to keep positive length. A subdivision identity proves coverage even when coordinates of unrelated edges reverse.

If σ = τ = −sign(E), set X = 2p + 3 − (t mod 2) and Y = 2q + 3 − (t mod 2). For X and Y at least 12, Theorem 1.2 gives the necessary inequality

~~~text
t ≤ (X−5)(Y−5)+32.
~~~

The proof also gives bounds for shorter arrays. When p = q = 10 the new upper bound on even t is 356, down from 444. The constructions cover all even t through 258. The intermediate values are unresolved by these tests. If p and q are both positive, at most the last tile remains unsettled by the reader. In some cases with a unique wall the reader does not certify smaller counts.

## Using the reader

Use Python 3.10 or later. For indexed constructions keep signed_strip.py, half_reader.py, diagonal_reader.py, diagonal_template.py and below_area.py on the Python module path. The transfer function, the basic board arithmetic and the decision tests need no companion modules.

~~~sh
python3 -B inverse_intervals.py 86 57 5 7 140 --index 139
python3 -B inverse_intervals.py 177 134 11 7 308 --index 307
python3 -B inverse_intervals.py 833 836 13 31 1728 --index 1727
python3 -B inverse_intervals.py 1458176 1458533 365 363 16051910
python3 -B inverse_intervals.py 1458176 1458533 365 363 16051909 --index 16051908
~~~

The first three requests fit. The fourth fails by the six-row test. One fewer fits, with the last tile at (1390651, 199650) of width 365 and height 363. An inconclusive result means that the current bounds leave a gap. For very large integers use a 0b or 0x prefix and the option --binary-output.

~~~python
from inverse_intervals import Board, Grid, Pallet, transport, witness

source = Board(5, 7, 2, 1, 1, 1, -1)
target = Board(11, 7, 2, 1, 1, 1, -1)
plan = witness(source)
units = []
for rank in range(source.n):
    x, y, w, h = plan.tile(rank)
    units.append(Grid(x, y, x+w, y+h, w, h))
grids = transport(source, target, units)
assert len(grids) == 25
assert sum(g.count for g in grids) == 308

pallet = Pallet(1458176, 1458533, 365, 363)
assert pallet.lower == pallet.upper == 16051909
assert pallet.tile(pallet.lower-1) == (1390651, 199650, 365, 363)
~~~

This small example starts from individual tiles to illustrate the retraction. On larger inputs supply existing grids directly. The arguments to Board are a, b, t, p, q, σ and τ. A Grid gives left, bottom, right and top coordinates and the two tile dimensions in that order. The Pallet constructor takes W, H and the two original tile lengths in either order. Pallet.fits returns True, False or None. Pallet.tile uses zero-based ranks in the certified packing and returns lower left coordinates and the tile dimensions in original units.

## Reproduce the finite calculation

Extract the single file inverse-intervals.tex from the archive. Its sole verbatim environment contains the complete C++17 calculation, also supplied as perimeter.cpp. Compile with assertions enabled.

~~~sh
c++ -std=c++17 -O3 perimeter.cpp -o perimeter
./perimeter
python3 -B audit_transport.py
python3 -B audit_intervals.py
python3 -B audit_chambers.py
~~~

The terminal lower bounds for depths four, five and six are −94, −126 and −145. After 13, 21 and 25 improving extensions, respectively, the distances stop decreasing. The fixed point proves the bounds for all lengths. No experimental cutoff is assumed.

The additional tests use literal exact covers, independent predecessor walks, physical occupancy checks, repeated changes of lengths, index checks with large parameters and comparisons with the earlier decision bounds. They are regression tests. The paper supplies the proofs. The PDF is compiled separately from the single-file archive with three passes of pdfLaTeX and shell escapes disabled.
