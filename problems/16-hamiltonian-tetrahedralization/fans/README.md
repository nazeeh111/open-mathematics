# Joining cycles and retaining tetrahedra

[Preprint](../fan-trees.pdf) · [LaTeX](../fan-trees.tex) · [Self-contained arXiv source](../fan-trees-arxiv.tar.gz) · [Lean scope](../lean/README.md#two-triangles-forming-a-cut)

Suppose a mesh has a spanning collection of cycles and at most one path. Lemmas 2.1 and 2.2 give three ways to join components through four active contacts. Theorem 2.3 applies when the chosen operations have disjoint old cell sets, the specified entrances and exits and the required strict piercings. A spanning tree of such operations suffices.

For the initial cones in Theorem 3.1, the **loss** of another mesh is the number of old cells absent. Each joint of the dissection tree has a cost of three or four determined by two signs. Under the spacing and orientation hypotheses, a cycle requires the sum of the costs. A path saves exactly the largest one. The lower bounds range over all meshes of the same polytope on its vertices. A mesh can change the diagonals of nontriangular facets and remove every old interface.

On a chain with the two end facets prescribed, Theorem 5.1 gives the sharp lower bound $\sum_i(h_i+1)$, where $h_i$ counts the sides of the shorter open arc in chamber $i$. The equality hypothesis asks for a strictly convex run with triangular bases.

## Examples

Entries for the three objectives give the number of final cells and the number of lost old cells. A dash means no end facets were specified.

| Input | Vertices | Quadrilateral facets | Initial cells | Cycle | Path | Prescribed ends |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [three](three.json) | 21 | 0 | 20 | 23, 3 | 20, 0 | 28, 10 |
| [four](four.json) | 21 | 0 | 20 | 23, 4 | 20, 0 | 28, 10 |
| [mixed](mixed.json) | 47 | 4 | 48 | 57, 11 | 54, 7 | 68, 24 |
| [wide](wide.json) | 72 | 1 | 72 | 78, 7 | 75, 3 | 105, 36 |
| [branch](branch.json) | 35 | 0 | 36 | 45, 11 | 42, 7 | — |
| [forks](forks.json) | 57 | 0 | 60 | 75, 17 | 72, 13 | — |

The first two have the same labeled faces, the same initial cell sets and different minimum losses for a cycle. In the fourth, the two terminal facets increase the path loss from 3 to 36. The ratio is unbounded even with just three chambers. The last two tests include branching.

## Exact replay

Use Python 3.10 or newer with assertions enabled, from this directory in a checkout of the project. The scripts need only the standard library and the project’s [homogeneous geometry](../attachments/check.py) and [mesh tests](../crossings/solid.py).

```sh
python3 -B verify.py
python3 -B audit.py
```

[verify.py](verify.py) reads the six JSON files directly. The rows in `points` are homogeneous integers $[X,Y,Z,H]$ denoting the actual points $(X/H,Y/H,Z/H)$. The pole `p` is the origin. Other points project to $(X/Z,Y/Z)$ with height $H/Z$. Each key in `rings` is a center. Its value lists the corners of that chamber in projected cyclic order. A triple in `seams` records two endpoints and the asserted weight. The free path keeps the interface `omit`. The lists in `cycle`, `path` and, when present, `prescribed` are full cell orders.

The checker verifies the dissection, spacing, convexity, supporting sets, sector bases and sign tests. It reconstructs `old` and recomputes every weight directly from determinants. For each output it checks the exact set of retained sections, loss and dual adjacencies, including the closing step or the prescribed end facets as applicable. All meshes must have the same supports, every vertex extreme, the correct exact volume and pairwise intersections equal to the convex hulls of the common labels. The circuit test includes coplanar quadruples.

[audit.py](audit.py) enumerates the abstract face incidences inside the two- and three-cell regions of Lemma 4.2 after every indicated old cell is lost and the interface is absent. The necessary incidence conditions leave one and four candidates respectively. Only the latter case has a crossing pair of visits, unique after fixing the order and direction of the ports. This calculation alone says nothing about the realizability of a candidate. The paper derives the two required strict signs. A separate six-vertex example checks both strict piercings and all three meshes in Lemma 2.2. The audit rejects six deliberate corruptions and runs the geometric checker on all eight weight patterns of a three-branch tree for each of the gap lengths four and five, and on 32 combinations of weights and flat facets on chains. The tree generator uses one common gap length, whereas the paper allows different lengths.

[make.py](make.py) regenerates the six files in its own directory. The tree construction uses rational points on successive arcs of a parabola. The chain construction uses the two parabolic rims in Theorem 6.2. To compare generated files without touching the supplied copies, run

```sh
work=$(mktemp -d)
cp make.py "$work/"
python3 -B "$work/make.py"
for f in *.json; do cmp "$f" "$work/$f" || exit 1; done
```

These computations test the constructions. They do not enumerate all meshes of the six polytopes. The universal quantifier in each loss lower bound comes from the proof. The separate problem of finding a suitable initial mesh and contacts on every convex three-polytope is still open.
