# Marked lines and quadratic certificates for pallet loading

[PDF](marked-lines.pdf) · [TeX](marked-lines.tex) · [Source bundle](marked-lines-arxiv.tar.gz) · [Complete the packing](uniform-stairs.md) · [Another certificate using vertical cuts](phase-strands.md)

The [paper](marked-lines.pdf) proves that an affirmative instance has an auxiliary word of **O((K+1)²) bits**. Here K is the allowed waste after dividing both tile sides by their greatest common divisor and rounding the scaled pallet dimensions down. The verifier runs in polynomial time in the combined binary lengths of the input and the proposed word, including malformed words.

The five inputs A, B, u, v, n are positive integers. The pallet is A by B, and n rectangles with sides u and v may be rotated by a quarter turn. With g = gcd(u,v),

~~~text
K = floor(A/g) floor(B/g) − n (u/g) (v/g).
~~~

Negative K rules out a packing. K can be exponentially large in the binary input length. This result leaves the general NP membership question open. The earlier allowed-waste reduction gives an arithmetic kernel and a fourth-power bound for a word listing every remaining tile. Here only the tiles encountered on selected lines are described. The accompanying uniform tiler completes the rest.

## What the certificate shows

[![A 17 by 11 pallet. Two vertical lines select ten tiles. A horizontal line through the vacancy selects two more. The completed packing has 31 tiles.](marked-example.svg)](marked-example.svg)

In the 17 by 11 example with 31 tiles of size 2 by 3, the certificate locates the vacancy at (8,2), the ten tiles in columns 5 and 11, and two more along the intervening part of row 2. The remaining 19 tiles are found from scratch. The data use 132 bits and four zero padding bits.

The observed lines reach the boundary directly or through another observed line. Removing the listed vacancies and every encountered tile leaves a region with connected complement. We encode one orientation bit per encounter. To restore positions, keep two lists of starting coordinates modulo the extent perpendicular to a line, one list per orientation. Each list can delete a full modulus of identical consecutive entries. A vacancy next to a cut requires two insertion ranks, and a shifted interval endpoint costs no extra bits. The reduction formula recovers the next two lists. Strips narrower than the product of the tile sides never require deleted entries to be restored.

The certificate describes the decision and, on the geometric branch, a kernel completion that can be lifted to a packing in original coordinates. Unobserved tiles may change. The lower bound in Section 6 concerns the number of bits used by this particular encoding for a supplied packing.

The [Lean replay](lean/marked-sweep.md) proves the 132-bit encoding and checks a physical completion with all 31 rectangles. It also proves that the optimum is 31 for real placements with rotations.

## Running the reader

The five numbers can be written in decimal or with a `0b` prefix for binary. For example, the command below checks 31 copies of a 2 by 3 tile in a 17 by 11 pallet.

~~~sh
python3 -B marked_lines.py 0b10001 0b1011 0b10 0b11 0b11111 --hex 4082008200084200802008401080100800
~~~

Use Python 3.10 or later with the standard library. Put [marked_lines.py](marked_lines.py), [waste_kernel.py](waste_kernel.py) and [stair_reader.py](stair_reader.py) in one directory or include their locations in PYTHONPATH. The first dependency comes from *A logarithmic kernel for pallet loading by allowed waste*. The second comes from *A uniform algorithm for tiling grid regions with a rectangle in two orientations*.

~~~sh
python3 -B marked_lines.py 17 11 2 3 31 --hex 4082008200084200802008401080100800
python3 -B marked_lines.py 5 5 2 3 4 --hex 4880
python3 -B marked_lines.py 5 5 2 3 4 --hex 4881
python3 -B marked_lines.py 20101 20302 100 101 40405 --hex 3c6521e0200080080100800014000001408000180000200107e0002000002000
~~~

The first two words recover 31 and four kernel tiles. The third is rejected because the padding is nonzero. The last recovers 125 kernel tiles that lift to 40,405 original tiles. A rejection of one proposed word alone does not establish that no packing exists.

~~~python
import marked_lines as ml
import waste_kernel as wk

X = (17, 11, 2, 3, 31)
raw = bytes.fromhex('4082008200084200802008401080100800')
assert ml.verify(*X, raw)
kernel_grids = ml.decode(*X, raw)
original_grids = wk.reduce_pallet(*X).lift(kernel_grids)
assert wk.check_grids(wk.Instance(*X), original_grids)
~~~

* `limits(*X)` returns a minimum number of **data bits** and a maximum number of **bytes**, computed without reading any word. The lower guard prevents a short invalid word from triggering construction of a huge numerical board.
* `decode(*X, raw)` returns None for a rejection, an empty tuple for arithmetic acceptance or a tuple of one-tile grids on the geometric kernel. `verify(*X, raw)` returns a Boolean. Use a bytes object, with the most significant bit first within each byte.
* `encode(*X, grids)` takes a verified packing of the kernel in the axis order given by waste_kernel.reduce_pallet. Each grid is (x, y, tile_width, tile_height, columns, rows). Use an empty tuple on arithmetic acceptance. The encoder does not search for a packing.
* Arithmetic acceptance uses only the empty word. Geometric lifting is provided only when the reduction retains a geometric kernel.

## Reproduction

~~~sh
python3 -B marked_figure.py --check
python3 -B audit_marked_figures.py
python3 -B marked_example.py
python3 -B local_phases.py
python3 -B replay_marked.py
~~~

The [illustration check](marked_figure.py) rebuilds the SVG from the decoded layout. The [figure audit](audit_marked_figures.py) checks the numerical diagrams, the table and the five commands above. The [example](marked_example.py) reconstructs Figure 1 and lists the stripe intervals, phase words and orientation bits. The [local replay](local_phases.py) compares 121,398 projection updates against directly observed adjacent tile profiles, with a separate rightmost-deletion calculation. It includes 3,892 pairs with an empty interval and 1,668 disjoint pairs, and checks 70 nested deletion histories.

The [physical replay](replay_marked.py) checks 179 certificates with 1,457 kernel tiles and 845 vacancies. It verifies the reserved tiles, equality of vacancy sets, coverage and lifts to the original dimensions. Tests include input scales of 2^1200, both rule choices, transposed boards, 77 malformed words, 1,000 single-bit mutations and a length guard on a geometric core too large to enumerate. The 48 mutated words that were accepted were checked as actual packings. A re-encoding can differ from its original stream when the tiler changes unobserved tiles.

The [source archive](marked-lines-arxiv.tar.gz) contains only [marked-lines.tex](marked-lines.tex), with four vector figures. Extract it in a fresh directory and run the following command three times with pdfLaTeX, amsart, lmodern, mathtools and TikZ installed.

~~~sh
pdflatex -no-shell-escape -file-line-error -halt-on-error -interaction=nonstopmode marked-lines.tex
~~~
