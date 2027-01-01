# Return levels and cyclic arrays in pallet loading

**Decision scope.** Under two strict minima the main theorem decides ordinary attainment of the area count. At a tie it decides attainment only for the two selected products. A construction proves ordinary feasibility. Excluding one choice leaves the other minimizing choices open, even when the rejected branch satisfies all the hypotheses.

A 718 by 2529 pallet fits 3982 tiles of size 24 by 19. If the thirty empty cells are paired by column residue modulo 24 and row residue modulo 19, every joint table with the necessary margins occurs. The minimum number of tiles of width 19 is 1588, independently of the choice of table.

The [paper](return-levels.pdf) gives two exact tests and a lower bound for a particular packet representation. Its [single-source archive](return-levels-arxiv.tar.gz) contains the [TeX source](return-levels.tex), including four TikZ figures. The [reader](return_sweeps.py) returns physical placements by rank without expanding the array or the list of return levels.

## What the tests decide

Supply positive reduced integers in the order W, H, a, b. The tile sides a and b are coprime. Let d be the number of column classes modulo a and let l = z d be the number of row classes modulo b. The reader defaults to d = 2, z = 1. The following conditions specify the input family.

~~~text
2 <= d,   1 <= z,   l < min(a,b)
N = floor(W H / (a b)) > 0,     W H - N a b = l S > 0
d + z S <= a,    S + l <= b
(W,H) = sigma (d, z S) modulo a
(W,H) = -tau (S, l) modulo b
~~~

A tie occurs when d + z S = a or S + l = b. Provide both signs explicitly as Python integers 1 or −1 at a tie. All table and orientation statements refer to that selection. With strict inequalities the reader infers the signs using both wall residues. Choose nu from 1 and −1 so h = nu times the inverse of b modulo a, reduced to its least nonnegative residue, is below a/2. Put w = (b h − nu)/a. Require l w < b and l h < a. This last condition always holds for d = l = 2.

The anchor dimensions and period differences are

~~~text
e = sigma nu,   f = tau nu
X = (W - d sigma)/a,    Y = (H + l tau)/b
m = S + d e f
g = (f X - m w)/b,      k = (e Y - z m h)/a
~~~

The first theorem assumes e = 1, g = −E < 0 and k >= E. For f = 1 every residue of −jb modulo w, j = 1 through E, must fit in the interval from 0 to X − b − dw. For f = −1 use jb at j = 0 through E−1. With two strict minima this decides the ordinary area count. At a tie the decision and the minimum number of width-b tiles concern only the selected products. For two classes on each axis it also realizes any permitted table at this minimum. The reader computes two sums of floors by Euclidean descent to avoid enumerating the residues.

The second theorem assumes d = l, e = f = 1, g = −1 and k in {−1,0}. It decides whether the orientation lower bound itself can be attained without a prescribed table, again within the selected products at a tie. If it fails, ordinary attainment can still be inconclusive. For equal class counts the reader tries both axis orders automatically.

The packet lower bound addresses a different issue. When a table is prescribed, a list of individual diagonal packets can require exponentially many records even for two classes and one filling sum per wall. This follows by routing positive boxes along increasing paths. In particular the existing per-edge transfer cannot remove all dependence on inverse distance using this representation. A cyclic array can describe the example compactly. The proof places no lower bound on arbitrary certificates.

## A tie can change the answer

With W = H = 22, a = 4, b = 5 and d = l = S = 2 the products tie modulo four. The first sign selects between the high residues 0, 1 and the low residues 2, 3. The second sign is −1.

~~~sh
python3 -B return_sweeps.py 22 22 4 5 --signs 1 -1
python3 -B return_sweeps.py 22 22 4 5 --signs -1 -1
~~~

The first query meets Theorem 1.1 with E = k = 1 and f = −1. Its legal interval ends at −2, so the command prints `impossible for selected products`. The second prints `inconclusive`. Figure 1 independently gives an ordinary packing of 24 tiles for the second choice. Its four vacant cells have both coordinates in {10, 11}. The twelve width-5 tiles in that packing are below the lower bound of 22 for the rejected choice. A negative decision for the whole board would require ruling out every minimizing choice, including any outside the hypotheses.

## Using the reader

Python 3.10 or later with the standard library suffices.

~~~sh
python3 -B return_sweeps.py 718 2529 24 19 --mixed 8 7 7 8 --horizontal 1588 --index 3981
python3 -B return_sweeps.py 1419 1405 29 23 --horizontal 925 --index 2988
python3 -B return_sweeps.py 485 1060 21 16 --span 2 --repeat 2 --index 1529
python3 -B return_sweeps.py 1056 4173 31 25
python3 -B return_sweeps.py 1303 1290 29 23
python3 -B return_sweeps.py 1303 1290 29 23 --horizontal 885
~~~

The first three requests attain their counts. Their last tiles have lower left corners (24,2510), (464,1382) and (464,1044). The fourth fails the necessary level test. The fifth is inconclusive, and the sixth rules out 885 tiles of width 23 on that same board.

The Python interface is `solve(W,H,a,b,mixed=None,horizontal=None,signs=None,*,span=2,repeat=1)`. Use `span=d` and `repeat=z`. Explicit signs are `(sigma,tau)`. A prescribed mixed table uses a pair of rows in the order of Section 2, only for d = l = 2. Its row index i refers to the x residue nu times (i − i0) + min(0, nu) modulo a, where i0 = 1 − e. Its column index j refers to the y residue −nu times (j − j0) + min(0, −nu) modulo b, where j0 = 1 − f. Thus one class list is reversed relative to increasing physical residues. The optional `horizontal` is the requested number of tiles of width b. A call returns `(True,layout)`, `(False,None)` or `(None,None)`, meaning attained, impossible or inconclusive within the selected products. An unsupported input raises ValueError. The counts are `layout.count` and `layout.horizontal`. A zero-based `layout.tile(rank)` gives the lower left x and y coordinates, width and height in the original reduced order.

Outside the stated tests a necessary condition can still reject. For d = l = 2 the second construction also accepts a range of prescribed tables. Each corner-avoiding square of order n contributes a diagonal value in [1, max(1, n−3)], and an unrestricted square of order n contributes a value in [0, n−2]. Add one per additional two-by-two corner gap. Values outside that interval yield an inconclusive result unless an independent necessary test excludes them. The reader makes no claim to maximize the orientation count or to classify the unrestricted problem.

Two width formulas have distinct roles when z > 1. In the Python board data, `return_width` is r = b − d w on the anchor board, while `band_rows` is b − l w, the number of physical tile rows in a return band.

## Independent checks

~~~sh
python3 -B verify_returns.py
python3 -B extract_returns.py
python3 -B verify_ties.py
~~~

[The main replay](verify_returns.py) compares 99,484 modular maxima with explicit lists and 23,690 candidate-minimum decisions with enumerated residues or split orders. It checks all 1,291 valid two-regular arrays of orders two through five, including 14,576 potential packets. It checks all physical tile ranks of 331 layouts, comparing 715,417 placements with the pallet, both original residue products and the applicable mixed tables. Additional samples include 60 exact return-band boundaries, both vertical signs, counts up to 2,607 bits and class counts of exponential size.

[The endpoint replay](extract_returns.py) starts with physical tiles, repeats the two endpoint retractions by direct subtraction and recovers the signed residue counts. Period strips and a square in either orientation yield six examples strictly above the orientation floor. In total it re-extracts thirteen packings and 72,491 tiles, including 21 boxes with horizontal return and positive vertical step. These are the negative terms in the signed projection.

[The tie regression](verify_ties.py) checks the two command-line responses and subtracts all 24 placed tiles in Figure 1 from the physical board. It also checks the transposed tie, explicit rejection for impossible table and orientation requests, both strict rejection paths, the two width formulas, the additional constructive table interval, and the packet example in all four axis and tile orders.

To rebuild the paper, extract the source archive into a fresh directory and run the following command three times. The archive needs an ordinary pdfLaTeX installation including amsart, TikZ, lmodern, microtype and mathtools.

~~~sh
pdflatex -no-shell-escape -file-line-error -halt-on-error -interaction=nonstopmode return-levels.tex
~~~
