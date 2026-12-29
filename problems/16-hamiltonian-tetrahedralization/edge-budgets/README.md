# Two vertices and dual path covers

[LaTeX](../edge-budgets.tex) · [PDF](../edge-budgets.pdf) · [arXiv package](../edge-budgets-arxiv.tar.gz) · [Reader’s guide](../guide.md)

The [paper](../edge-budgets.pdf) and [source](../edge-budgets.tex) give
two examples on `36k + 3` vertices for every integer `k >= 4`. One is
in general position. The other has a single polygonal facet. Each has
a specified edge with endpoints called the poles.

An ordinary mesh uses only the vertices of the given polytope.
In every mesh with a Hamiltonian path in the face-adjacency dual,
at least `k - 2` cells miss both poles. Exactly that many suffice.
For every nonnegative integer budget `r` on missed cells, the least
number of disjoint paths covering the dual is

```text
max(1, ceil((k - r + max(2 - r, 0)) / 2)).
```

The same formula holds for a budget of `r` interior edges missing
both poles, or `r` strict flips from the starting mesh. Both families admit traversals.
This result leaves the general existence question in TOPP 29 open.

## Replay

From this directory, with Python 3.10 or later, assertions enabled,
and a C++17 compiler, run

```sh
python3 -B check.py
python3 -B regular.py
python3 -B edges.py
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic short.cpp -o short
./short
```

The programs need no third-party libraries, network access or input
files. The C++ program throws on a failed check and the Python
programs stop on an assertion failure.

* `graft.py` contains the coordinates, triangulated boundary, cells,
  prescribed flips and explicit paths. The labels `-2` and `-1`
  denote the poles. The sites are numbered from `0` to `36k`.
  In each homogeneous row `(L, X, Y, Z)`, divide `(X, Y, Z)`
  by `L + Y + Z` to get affine coordinates.
* `check.py` computes all 120 local slopes and checks 210 four-site
  determinants in the single-block example. It tests the 19 possible
  links by path search, and separately reproduces the seven matchings
  and residual cycles in Lemma 3.1. It checks both realizations for
  `k = 4, 5, 7, 8`. Tests include supporting facets, angular order,
  signed face cancellation, flip circuits, every budget up to the
  first traversal, coverage of the nodes and every step of the paths.
  For `k = 4` it checks all site triples against the poles.
  For `k = 4, 5` it also checks every subset of the designated flips
  and recovers the changed groups from the resulting cells.
  Three negative controls deliberately supply invalid inputs.
* `regular.py` uses rational arithmetic at the simultaneous equality
  of the lifting inequalities. It recovers exactly the prescribed
  equalities, checks strictness elsewhere and verifies all five-point
  exchange signs for `k = 4, 5, 8, 17` in both realizations.
* `edges.py` checks which site pairs share a facet and counts the
  interior edges avoiding both poles in both families for every
  displayed budget at `k = 4, 5, 7, 8`.
* `short.cpp` checks the finite lower bound on the obstruction size
  in Theorem 3.2. It generates both sides of an angular chain by
  polygon recursion. Up to exchange of the two sides, at length eight
  there are 317,654 pairs without common chords on the sites.
  The full chain succeeds in 227,706 and a shorter link succeeds
  in the remaining 89,948. The program includes a length-one control.

## Reading a witness

For the eight-group polygonal example at the first successful budget,
the following prints the entire traversal as ordered vertex tuples.

```sh
python3 -B - <<'PY'
from graft import rows, paths
points = rows(8, True)
cover, flips = paths(points, 8, 6)
assert len(cover) == 1 and len(flips) == 6
print(len(points), "vertices,", len(cover[0]), "tetrahedra")
for cell in cover[0]:
    print(cell)
PY
```

The output starts with 291 vertices and 741 tetrahedra. For the
general position example replace `True` by `False`.

The signed face and lifting tests replay the specified constructions.
The proof for arbitrary sizes and the all-mesh lower bound use the
edge sections, endpoint counts and slope estimates in the paper.
The finite enumeration for Theorem 3.2 is separate from that bound.
