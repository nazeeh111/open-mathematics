# Uncovered corners and boundary profiles in pallet loading

[Paper](uncovered-corners.pdf) · [LaTeX](uncovered-corners.tex) · [Source archive](uncovered-corners-arxiv.tar.gz)

The article gives two tests for whether a pallet can reach the floor of its area ratio. It applies to the reduced unit-residue family in equation (1), with both walls expressible as sums of the two tile sides. A failure rules out the area floor. Passing the tests alone does not decide feasibility.

The first test measures the area left uncovered beside the corners of squares in a rotated auxiliary packing. At limiting step fraction $2/5$ it lowers the upper coefficient of the turn count per unit of $pq$ from $25/18$ to $50/41$. The second test integrates a row bit over the height. It improves the finite boundary estimate near fraction $1/3$. The two tests are independent and their area corrections cannot simply be added. The [lattice argument](mesh-bound.md) further lowers the coefficient at $2/5$ to $25/21$. The finite thresholds remain open in general.

## Replaying the checks

Run the following command with Python 3.10 or newer and assertions enabled. It needs only the standard library.

~~~sh
python3 -B verify_uncovered.py
~~~

The [arithmetic test](corner_bounds.py) evaluates the upper bounds. The [replay](verify_uncovered.py) checks them with integer and rational arithmetic. It also constructs the eight physical grids for the examples, verifies every grid's tile divisibility and containment, checks all pairs for overlap and verifies the total area. The largest runs use $n=2^{8192}$. They verify grids without listing their individual tiles. Smaller boards are checked at the tile level as well.

~~~python
from verify_uncovered import instance, lower_grids

board, optimum = instance(80, "corner")
assert optimum == 2_599_711_178_642
grids = lower_grids(board)
assert len(grids) == 8
assert board["flags"]["corners"] is False

board, optimum = instance(16, "profile")
assert optimum == 21_353_285_183_831
assert board["flags"]["vertical strips"] is False
~~~

Each grid record gives the lower left coordinates, full grid width and height, and tile width and height, in the original wall order. The two example families use $p=q=n$ and both short signs positive. The direct entry point `test(a,b,t,p,q,e,f)` assumes reduced coprime lengths in the paper's order. Its `e,f` are the signs after naming the shorter lengths positive. Each returned flag is a necessary inequality. When the signed lower bound for the number of large boxes is zero, no flags are needed.

## Source

The source archive contains only `uncovered-corners.tex`, including the vector figures and bibliography. To reproduce the paper, extract the archive in a clean directory and run the following command three times.

~~~sh
pdflatex -no-shell-escape -interaction=nonstopmode -file-line-error -halt-on-error uncovered-corners.tex
~~~
