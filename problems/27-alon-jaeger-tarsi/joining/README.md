# Joining annihilator tests and nowhere-zero vectors over the five-element field

The three results are homogeneous avoidance in rank 12 at length 27 and rank 17 at length 36 with nonpositive surplus on proper subspaces, and avoidance through rank 22 with maximum surplus one. Here surplus means the number of positions in a subspace minus twice its dimension. In particular the nowhere-zero witnesses of every invertible matrix through order 22 over F₅ span the input space.

## Reproduction

From this directory, or the extracted `anc` directory, run

```sh
python3 -IB replay.py
```

Use Python 3.10 or later and a C++17 compiler named `c++`. No solver or external data is required. The driver compiles into a temporary directory and compares complete outputs to `tables.txt`. An interrupted program does not certify any unvisited cases. The geometric arguments establishing coverage are in the paper.

* `examples.py` checks all 11,520 pairs of an invertible order-two matrix and an extra nonzero form, a ternary counterexample below the field-size threshold, and eight witness bases with a further nonzero form at each of orders 12, 15, 17 and 22. These are regression tests.
* `profiles.py` enumerates sorted weight patterns including unused budget, grouped by ambient rank, cohomological degree and number of checks. The third support test on seven projected columns applies for at least two checks and quotient rank at least five.
* `products.cpp` works after dividing out a basis product. It computes the image rank and the rank of the predicted kernel independently in every tested degree. Rows give length, rank, visits and multiplication ranks in degrees four and, where used, five. For the last row the two independent doubled points are marked. There can be other doubled points.
* `planes.cpp` uses `frames.h`, also used in the multiplication check. The columns give length, number of weighted lists, recursive calls and survivors. The search tests all original relations forced by the chosen contractions. A decomposable product that vanishes on the projected subspace alone is insufficient.
* `choices.cpp` counts three-check lists by weight pattern and the first applicable identification rule, trying each possible single triple before the directed choices. It gives total visits, single triple, arrow involving a four, and directed cycle.
* `heights.cpp` computes coefficient tests on six heights. The first group in the paper, a removed unit, is omitted in the output patterns. The other entries are visits and systems attaining rank six.
* `fibres.py` checks three distinct lifts over six positions, then the four-list sumset. The two direction patterns `2211` and `221001` differ by the ratio of the singleton slopes after normalizing the doubled points. The 156 projective choices are tested on every pattern. The final three rows give the slope, minimum sumset size and number of normalized lists.

## Lean 4

With Lean 4.19.0 the following files need only the standard distribution.

```sh
set -eu
for f in Counts Rows
do
  lean -j1 -DwarningAsError=true "$f.lean"
done
```

`Counts.lean` verifies arithmetic consequences of the rank, support and induction bounds. `Rows.lean` verifies the length-nine row argument from the stated coefficient conditions. The files report their axiom dependencies. The passage to these hypotheses, the geometric classification, the finite search outputs and the full theorem at five are outside the formal verification.
