# Exterior changes around a nonconvex edge star

[Read the paper](../nonconvex-stars.pdf) · [LaTeX](../nonconvex-stars.tex) · [Self-contained arXiv source](../nonconvex-stars-arxiv.tar.gz)

A pull is the tetrahedralization formed by coning all far facets to a single vertex. In the examples here, every cycle in a specified spanning cycle cover of the pull passes through the same nonconvex edge star. How much must change outside that star?

For each integer `k >= 2`, there is a rational convex three-polytope on `14k + 6` vertices in general position. If at most `r` old exterior tetrahedra can disappear, the sharp minima over **all** vertex tetrahedralizations are

| Target | Minimum number of components | First possible with one component |
|---|---|---|
| Disjoint spanning cycles | max(1, k + 1 − r) | k exterior losses |
| Disjoint spanning paths | max(1, ⌈(k − r)/2⌉) | k − 2 exterior losses |

An old exterior tetrahedron survives exactly when its four vertices form a cell in the new mesh. Any number of old cells in the star can disappear. Nothing requires the new traversal to preserve any old dual edge.

These examples admit Hamiltonian cycles. The obstruction applies to retaining the exterior of a specified star. It leaves [TOPP 29](https://topp.openproblem.net/p29) unresolved.

## Reproduce the checks

In this directory run both programs with Python 3.10 or later, using the standard library and assertions enabled.

```sh
python3 -B verify.py
python3 -B block.py
```

The programs need no network, input downloads or third-party packages. They stop on a failed assertion. Neither uses floating-point coordinates or numerical tolerances.

### Geometric certificates

[`verify.py`](verify.py) contains the full deterministic construction. It first checks the four-cycle used at both ends of each width-six group. A path entering a disk from the middle has one possible spanning route to the star and none to the neighboring group.

For each instance it checks all hull supports, the modular general position certificate, cyclic angular order, the ten forbidden chords per group, the base visibility tests and the extra proper crossing for the last flip. Each strict flip is tested with the five signed affine minors and oriented boundary equality. The scripts check the initial factor and the new covers by their complete cell lists, disjointness, full-face adjacencies, exterior losses and oriented boundary. The flip tests ensure that the new cells fill exactly the old geometric regions.

| k | Vertices | Initial cells | Exterior cells | Visibility tests | Cycle witnesses | Path witnesses |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 34 | 50 | 36 | 250 | 3 | 1 |
| 3 | 48 | 72 | 52 | 585 | 4 | 2 |
| 4 | 62 | 94 | 68 | 1060 | 5 | 3 |
| 5 | 76 | 116 | 84 | 1675 | 6 | 4 |
| 8 | 118 | 182 | 132 | 4360 | 9 | 7 |

For cycles the witnesses cover every loss allowance from 0 to k. For paths they cover 0 to k − 2. Larger allowances reuse the final witness.

To inspect exact coordinates, for example, run

```sh
python3 -B -c 'from verify import cloud; rows, rim, outer, disk, paths = cloud(2); print(rows[:5])'
```

Each row `(a,b,c,d)` denotes the spatial point `(a/d,b/d,c/d)`. Rows 0 and 1 are the poles p and x. The lists `rim` and `outer` give the row indices of the two boundaries. Each triangle in `disk` gives one tetrahedron by adding p. The list `paths` orders the exterior triangles wedge by wedge. In the local flip routine the short codes 0 through 6 denote rim sites, 7 is p, 8 is x and 9 is the local outer site R₃.

### Local obstruction

[`block.py`](block.py) is an independent graph check. It derives the allowed local configurations from the isolation lemma. In the program, digits 0 to 6 name the rim sites, uppercase letters A to G name the outer sites, and lowercase letters a and b name the two centers. Each of the 125 four-element subsets of the nine local vertices containing a private site is considered. The ten forbidden rim chords leave 20 candidates. Testing all 1,048,576 subsets for the required face incidences leaves 19 subsets. Excluding pairs lying on the same side of a shared face through p and two rim vertices leaves seven, with 22, 23, 23, 24, 25, 26 and 26 cells including the 16 retained exterior cells.

For each case, the unpaired faces off the hull give four possible exits with distinct owners. An acyclic routing with two used edges at every cell of the group needs either one path using two exits or two paths using all four. The program tries every one of the six single pairs and three partitions into two pairs. None gives a cover. Thus an intact group needs a path end or a whole cycle inside it. The test assumes neither the column decomposition nor any forced passage through the two end disks.

## Scope and provenance

The lower bound for arbitrary new geometric cells and the existence of examples at all sizes are proved in the paper. The finite checks do not enumerate all tetrahedralizations, and no formal verification in Lean is claimed.

Nazeeh Abdul-Hadi developed the research framework and directed the investigation. OpenAI Codex developed the arguments, programs, figures and manuscript within that project.
