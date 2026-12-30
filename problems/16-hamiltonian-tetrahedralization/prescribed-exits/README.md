# Adding an edge at a prescribed vertex

[Preprint](../prescribed-exits.pdf) · [LaTeX](../prescribed-exits.tex)

Fix a vertex `p` of a convex three-polytope with minimum degree at least four. Triangulate the facets missing `p` and cone each resulting triangle to `p`. If a vertex `x` is absent from some tetrahedron, the paper gives a way to add an edge at `x` while enlarging a specified part of a path. The construction takes one or two moves, keeps two specified contacts, and uses the given coordinates. A common vertex order for all the facet fans always suffices for one move. Some independent choices of the facet diagonals require two.

The papers in this collection concern [TOPP 29](https://topp.openproblem.net/p29). An insertion here chooses its own omitted cells and contacts. A path on the remaining cells must still use that visit with those contacts. The paper does not establish that such a path exists on every input.

## Replay

Run the four scripts here with Python 3.10 or newer and the standard library. Leave assertions enabled.

```sh
python3 -B local.py
python3 -B family.py
python3 -B witness.py
python3 -B batches.py
```

* `local.py` checks exact integer signs for a strict flip and for a boundary switch. It also checks the longer construction where a diagonal change on a pentagon prepares a strict flip.
* `family.py` constructs the examples of Section 6 at `m = 1, 2, 3, 8, 19`. It checks the denominators and bounds of the affine coefficients before the common coordinate scaling, all supporting inequalities, actual vertex degrees, total volumes, face incidences, exchanges and ordered visits. For the first three examples it tests the graph after every set of at most three vertex deletions.
* `witness.py` finds the two-contact insertion for each ordered pair of distinct vertices in the example at `m = 2`. It uses two choices of diagonals for each apex. The 1,512 requests give 1,362 strict flips, 122 boundary switches, 24 aligned switches and four preparations followed by aligned switches. The routine `witness` takes a valid pull whose apex has label zero. Setting `full=True` prints the contacts, the missed cells and the new order.
* `batches.py` constructs the six classes of Section 5 on the first two examples, checks the distinct facet assignment for sites that require two moves, performs each class and verifies the resulting edges. A separate run uses a single common vertex order for all facets. It tests 210 and 756 ordered pairs, respectively.

All coordinates are rational before scaling. The scripts use integer determinants for the orientation predicates. They verify finite instances of the constructions. The proofs of the general bounds, including the lower bound for any sequence of moves, are in the paper.

## Export one family member

To save the 28-vertex example, choose a new output filename.

```sh
python3 -B family.py 2 --save example.txt
```

Each line begins with a record type followed by integers separated by spaces. Vertex labels start at zero. The pulling vertex is 0, and the opposite pole is 1.

| Record | Contents |
| --- | --- |
| `vertex` | Label and three integer coordinates after one common positive rescaling |
| `facet` | Vertex labels of one true facet in cyclic order |
| `targets` | The nine labels `x u0 u1 u2 u3 w0 w1 w2 w3` of one modified face |
| `initial` | A tetrahedron in the original spanning order with the two end contacts |
| `partial` | A tetrahedron in the marked path with two omissions per target |
| `switch` | A tetrahedron in the spanning order after one boundary switch per target |
| `gain` | A tetrahedron in the spanning order after both moves per target |

Within each order the lines are in traversal order. Each tetrahedron is a set of four labels printed in increasing order. The two end faces in every list are `0 2 3` and `0 2 5`. For example, the partial order for `m = 2` has 44 tetrahedra and each spanning order has 48. Only the last order has the required new edge at every target.
