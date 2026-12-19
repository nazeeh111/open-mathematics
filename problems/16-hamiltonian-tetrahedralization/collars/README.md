# Two layers, marked paths and obstructions to retaining a cone

[Preprint](../collars.pdf) · [LaTeX](../collars.tex) · [arXiv source package](../collars-arxiv.tar.gz) · [Formal scope](../lean/README.md#gluing-along-a-two-factor)

The input to a meshing problem is a fixed convex polytope. These examples use disks on its boundary to connect a cone over an inner hull to the remaining cells. A separate theorem limits which cones a mesh can retain. The same examples that exclude all of a specified collection of cones admit Hamiltonian cycles. They leave unrestricted TOPP 29 open.

## Direct verification of the meshes

From this directory with Python 3.10 or newer run

```sh
python3 -B audit.py tetra.json sparse.json odd.json hard.json
```

Each file gives integer `points`, oriented `boundary` triangles and a cyclic order `cycle` of four-element sets of indices, all numbered from zero. The checker imports no construction code, ignores the construction metadata and derives the outer triangles from the cells. It checks nonzero determinants, uniqueness, opposite signs on paired triangles, actual supporting planes, individual extremality, the polygonal facet groups, Euler's count, a volume sum based at the barycenter and all dual steps, including closure. The positive-chain lemma in the paper proves sufficiency for face-to-face coverage. The checker supports triangular and quadrilateral facets. It also rejects six corruptions of the smallest certificate.

| File | Vertices | Cells | Triangles on the boundary | Quadrilaterals | Dual degrees 2, 3, 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| [tetra.json](tetra.json) | 48 | 81 | 92 | 4 | 12, 68, 1 |
| [sparse.json](sparse.json) | 105 | 199 | 206 | 0 | 30, 146, 23 |
| [odd.json](odd.json) | 740 | 1469 | 1476 | 0 | 17, 1442, 10 |
| [hard.json](hard.json) | 1888 | 3433 | 3772 | 55 | 492, 2788, 153 |

The last three start with the [84-vertex realization](../hard-instance/polytope.json) of the pull obstruction of [Escalona, Fabila-Monroy and Urrutia](https://arxiv.org/abs/1210.5484). They are three **different expanded polytopes**. The coordinates of the original vertices undergo one common integer scaling. No points are inserted during tetrahedralization of any listed hull.

## Reconstruct the examples

```sh
d=$(mktemp -d)
python3 -B lift.py template
python3 -B lift.py tetra --fac 7 --stride 1 --apex 0 --out "$d/tetra.json"
python3 -B lift.py hard --fac 35 --stride 3 --apex 0 --out "$d/hard.json"
python3 -B sparse.py hard --fac 35 --out "$d/sparse.json"
python3 -B obstruction.py --out "$d/odd.json"
for name in tetra hard sparse odd
do
  cmp "$name.json" "$d/$name.json" || exit 1
done
```

[graph.py](graph.py) reads a proper three-edge coloring as three neighbor indices per vertex, in the order A, B, C. The complement of the induced cycles must be connected and nonempty. Each triple in the optional forbidden set gives an outer node and two distinct local indices in increasing order, with 0 for A, 1 for B and 2 for the base. A returned cycle respects these restrictions. Failure concerns just the two states per switch. [tree.py](tree.py) starts with the vertical state, uses Kruskal's algorithm with nonnegative horizontal costs, then removes isolated two-node detours between neighboring inner nodes. Optimality refers to the horizontal cost before shortening.

[lift.py](lift.py) checks the [disk table](patch.json) and realizes a full layer. The option `--fac n` sets the old coordinate scale to 30 times 10 to the power n. A positive `--stride s` uses the coplanar disk at facet indices divisible by s. Rational solutions for midpoint displacements are rounded once during example generation. The resulting integer signs are checked without tolerances. [sparse.py](sparse.py) tests all six color permutations for each apex of the chosen colored core and realizes the least number of split sides encountered, breaking ties deterministically. For the 84-point core this gives 21 split sides after shortening, compared with 88 immediately before shortening. It is a minimum over those trials.

To include every apex on smaller cores and an apex of degree 21, run

```sh
python3 -B lift.py tetra --fac 7 --stride 1
python3 -B lift.py ico --fac 7 --stride 3
python3 -B lift.py poles --fac 10
python3 -B sparse.py tetra --fac 7
python3 -B sparse.py ico --fac 7
python3 -B sparse.py poles --fac 10
```

## Independent finite checks

```sh
python3 -B small.py
python3 -B caps.py
python3 -B fragment.py
python3 -B ../hard-instance/verify.py
python3 -B ../gluing/check.py
python3 -B ../gluing/family.py 13
python3 -B ../gluing/seam.py
```

[small.py](small.py) fixes a normal form for the alternating cycles on 4, 6, 8 or 10 labels and tries every remaining matching yielding a connected simple cubic graph. It enumerates the states directly and compares existence against the connectivity test for every assignment of one or both states to each switch. For each deletion set it also compares the unweighted and a nonnegative weighted minimum to the tree construction. Isomorphic copies can occur.

| Colored graphs | Graphs with a choice of deleted cycles | Several cycles deleted | Repeated outside neighbors | Restrictions | Feasible | Shortened |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 649 | 7325 | 244 | 4718 | 214463 | 172140 | 3133 |

[obstruction.py](obstruction.py) checks the old [157-cell order](../gluing/cycle.json), constructs the seven-site cap on each old facet, checks the intermediate 248-site core and applies the nine-triangle substitutions. The expanded 740-site order has at least 191 missing triangles over old edges at each apex. The written lower bound for arbitrary Hamiltonian paths only requires a defect in each fragment not receiving an endpoint. [caps.py](caps.py) checks both kinds of disk substitution, including every rotation of the 69-triangle disk. Over the 84-site hull the larger substitution gives a combinatorial order of 11,309 cells on 5,660 sites. Its geometric justification is the lifting and section proof in the paper. Only the smaller substitution has a stored integer hull.

[fragment.py](fragment.py) enumerates all 413 perfect matchings on the specified 38-node cubic graph. Every complement is disconnected. The script reproduces the [3,674-node proof tree](fragment.json) for [Fragment38.lean](../lean/Fragment38.lean). The independent cycle search in [the earlier checker](../hard-instance/verify.py) makes 32,968 recursive calls and finds no Hamiltonian cycle. The input comes from the first record in [Brendan McKay's planar graph catalogue](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). We use the dual triangles with relabeled sites and derived edge, cut and proof data.

The preprint includes the tables needed to check the arguments without downloading this software. The formal statements cover selected combinatorial implications, paths and determinant calculations. They do not formalize the geometric gluing theorem or assert a proof of TOPP 29.
