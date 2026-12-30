# Prescribed end faces in angular constructions for Hamiltonian tetrahedralizations

[Paper](../angular-turns.pdf) · [LaTeX](../angular-turns.tex) · [arXiv source](../angular-turns-arxiv.tar.gz) · [Companion paper](../edge-budgets.pdf) · [Guide](../guide.md)

Sweep a half-plane about an edge of a convex three-polytope. Suppose
the other vertices occur in distinct directions and form a path in
a boundary triangulation. The two ends of the edge are called the
poles. Require both poles to be strictly inside the supporting
half-space at each boundary triangle missing both of them.

The paper gives conditions for a mesh with a Hamiltonian dual path
between the two boundary triangles incident to the edge.
For instance it suffices that no two consecutive sites of the
angular path are both nonadjacent to one fixed pole in the boundary
triangulation. A different criterion uses convex pieces in projection
from one pole. Neither criterion requires general position.

## When choosing the ends has a cost

For the two families in [the companion paper](../edge-budgets.pdf)
the following are exact minima of the number of cells containing
neither pole. There are `36k + 3` vertices, with `k >= 4`. The three
possible contact pairs come from the three facets at the simple pole.

| Request | Minimum | Meshes allowed |
| --- | ---: | --- |
| Free ends, companion result | `k - 2` | All |
| Any one fixed pair | `k` | All |
| Two pairs in one mesh, omitting turn t | `3k - n(t)` | Specified cube |
| All three pairs in one mesh | `4k` | Specified cube |

The cube consists of independent choices of five geometric exchanges
in each group. The number `n(t)` counts the groups where requesting
turn t at the top forces the two axial contacts inside the group.
The proof gives a three-coloring rule for this count.

In the two examples on 147 vertices the initial mesh has 367 cells.
At budgets zero through four, the minimum numbers of paths with
the axial contacts at the ends of one path are 3, 3, 2, 2 and 1.
Preparing for all three turns in the cube uses 16 exchanges. The
resulting mesh has 383 cells.

The common-mesh lower bounds in the last two rows are restricted to
the cube. The unrestricted existence problem in
[TOPP 29](https://topp.openproblem.net/p29) remains open.

## Replay

Run the following commands here with Python 3.10 or later and
assertions enabled. No external packages, data or network access
are needed.

```sh
python3 -B angular.py
python3 -B examples.py
python3 -B tiles.py
python3 -B verify.py
```

- `angular.py` implements the two recursions in Theorem 3.1.
  It checks abstract polygon forests, the path and the labeled
  boundary. At m = 6 there are 6,743 ordered pairs without common
  nonunit edges. Of these, 4,923 satisfy the sufficient test using
  the first three rules. Applying the rules only when a conflict
  occurs succeeds in 5,801 pairs in this run. This is an abstract
  enumeration. It does not assume every pair is realizable.
- `examples.py` derives the boundary planes from exact determinants.
  For each constructed order it checks the boundary, incidence,
  positive volumes, the sum of volumes, all cell intersections and
  the prescribed ends. The printed volume is six times ordinary
  Euclidean volume. The examples include the ten-site obstruction,
  each type of rerouting and two quadrilateral facets on one hull.
  Missing, repeated and reversed cells serve as negative controls.
- `tiles.py` uses central projection and the convex pieces of
  Theorem 4.1. Example 4.2 gives 15 cells with a strict exchange
  or 14 cells with a diagonal switch in a quadrilateral. Further
  tests combine a transfer with a strict exchange and split a larger
  polygon into three convex pieces.
- `pieces.py` defines the rational families, the mesh, the local
  exchanges and their explicit path orders. Labels `-2` and `-1` are
  the poles. The initial coordinates and block data are those of
  [Two vertices and path covers of the dual of a tetrahedralization](../edge-budgets.pdf).
- `verify.py` checks all 19 links in one unchanged block and all
  32 combinations of exchanges in a group. It recovers local
  turn costs by path search. For both realizations at k = 4, 5
  and 8, it checks the supporting planes, signed face cancellation,
  simultaneous equalities in the lift, strict flip circuits, all
  seven nonempty sets of requested turns and every budget through
  k. For k = 4 and 5 the checks also cover all 5 and 14 top polygon
  triangulations, respectively. A separate color propagation
  checks the permutations and the optimum over the flat polygon.

These are finite checks supporting the mathematical arguments.
The proof for arbitrary size uses the endpoint obstruction and
coordinate lemmas in the companion paper. The convex completion
argument in Section 4 is included in full with credit to
[Preserving radial interfaces](../radial-interfaces.pdf).
There is no claim of a Lean formalization of this paper.

## Building the paper

The source is a single amsart file with inline TikZ diagrams and
bibliography. From the parent directory, compile three times with
pdfLaTeX. The final log should have no unresolved citations, missing
characters or bad boxes.

```sh
for pass in 1 2 3
do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode angular-turns.tex
done
```

Nazeeh Abdul-Hadi selected the problem and directed the investigation
and requirements for exact geometry, verification and presentation.
OpenAI Codex developed the arguments and programs, wrote the
manuscript and ran the checks.
