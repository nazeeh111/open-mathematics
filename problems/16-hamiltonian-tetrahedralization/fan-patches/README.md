# Hamiltonian passages through tetrahedra over a simple polygon

[Preprint](../fan-patches.pdf) · [LaTeX](../fan-patches.tex) · [arXiv source](../fan-patches-arxiv.tar.gz)

The region is a union of cones from a vertex of a convex three-polytope. The selected far triangles project to a simple polygon with every site on its boundary. We fix two lateral faces and want a single visit through the region between them.

- **Figure 1 and Theorem 2.2** explain how to add a branch of any depth when a specified corner sees it. The construction uses the minimum number of moves. A flat case changes a diagonal in a true far facet and omits a zero-volume cell.
- **Theorem 3.1** describes all fillings of the region with the far and lateral triangles fixed.
- **Theorem 4.1** shows that a planar strip suffices through six sites when diagonals in far facets may be chosen. At seven sites a strip can leave four cells stranded in space. The complete polytope in that example has a Hamiltonian pull.
- **Proposition 5.1** constructs a patch needing one round per move.
- **Theorems 6.1 and 7.1** compare the fewest flips with the fewest parallel rounds in a convex fan with two specified contacts. Using the fewest flips forces the number of rounds to grow as the square root of the number of sectors. In general position additional flips reduce the depth to the logarithmic halving bound or one more. A planar rim can force the larger depth even with unlimited work. The exact depth for eight sectors is determined by two oriented volumes.
- **Theorem 8.1** gives a sharp lower bound on work at the halving bound. For $m=2^h$ this is $m-1+\sum_{j=1}^{h-1}\lfloor 2^j/3\rfloor$, plus one when $h$ is odd and at least three. The moment curve attains it. If no four rim sites are coplanar the same amount of work suffices within one further round.

The seven-site example obstructs a prescribed local passage. It does not disprove [TOPP 29](https://topp.openproblem.net/p29). The paper supplies a sufficient gluing condition and leaves the choice of compatible patches for arbitrary convex polytopes open.

## Replay

Run from this directory with Python 3.10 or later, without optimization. No external packages or input files are required.

```sh
python3 -B strips.py
python3 -B patches.py
python3 -B visible.py
python3 -B depth.py
python3 -B optimal.py
```

**`strips.py`** reproduces the finite step of Theorem 4.1. It generates the binary choices defining each initial strip. The search includes every abstract history in which a removed diagonal never returns. A move on two original triangles that leaves a transverse diagonal can be put first and yields a shorter descent from another strip. The program reports counts before and after that exclusion, then tests exact common-face adjacency for each remaining list of cells.

| Sites | Left advances | Histories | After exclusion | Failures |
|---:|---:|---:|---:|---:|
| 4 | 1 | 4 | 2 | 0 |
| 5 | 1 | 21 | 9 | 0 |
| 6 | 1 | 272 | 104 | 4 |
| 6 | 2 | 408 | 136 | 0 |

The program checks all four exceptional histories by name. The pentagon argument in the paper excludes them from any shortest geometric descent. No enumeration of coordinates enters that argument.

**`patches.py`** first verifies the support inequalities, projected triangles and directed polygon changes for the five-site and seven-site examples. It also reconstructs the list of fillings independently of the flip theorem. It clears the positive denominators in the given coordinates, generates every tetrahedron, and matches signed faces to the oriented boundary of the initial cones. An unmatched interior face requires the opposite orientation and each oriented face may occur only once. The volume sum cannot exceed that of the region. Every actual filling satisfies these tests. The resulting lists agree exactly with fillings constructed by the verified polygon changes.

| Sites | Distinct fillings | Passages possible | Directed changes |
|---:|---:|---:|---:|
| 5 | 3 | 1 | 2 |
| 7 | 6 | 0 | 6 |

**`visible.py`** realizes the schematic polygon of Figure 1 with rational data. It checks both a strict repair with four flips and a repair with one boundary switch and three strict flips. The order is updated by tracking the two faces at each visit, including faces leading to previously created cells. It also checks the general-position example of Proposition 5.1 at every size from 2 through 16.

**`depth.py`** verifies the two schedules with 2 through 33 sectors. It uses integer moment-curve inputs, two quartic families with mixed signs and exact coplanarities, and planar rims. At each flip it reconstructs both sides of the affine circuit from signed determinants, checks the actual input cells and disjointness in the round, and finally tests both contacts, coverage and adjacency. The group tests cover simultaneous and successive flips with and without child passages. The exact quartic example with eight sectors uses pole heights of magnitude \(10^{15}\). Enumerating the possible halving schedules by signed circuits gives 1, 1 and 12 distinct meshes after the successive rounds. None of the twelve final meshes has the prescribed passage.

**`optimal.py`** independently replays the terminal six-site obstruction at the two moment-curve configurations of Figure 6. The program generates both directions of every nonaxial circuit move. For each initial state it obtains 1, 3, 9 and 15 states at depths 0, 1, 2 and 3. It checks the exact adjacency with one prescribed exterior interval at each side. The proof itself excludes the configurations for every orientation, including tied signs. The program then checks the sharp schedules for every power of two from 2 through 1,024, using actual integer moment-curve coordinates.

| Sectors | Minimum rounds | Least work at those rounds |
|---:|---:|---:|
| 4 | 2 | 3 |
| 8 | 3 | 9 |
| 16 | 4 | 18 |
| 32 | 5 | 40 |
| 64 | 6 | 81 |
| 128 | 7 | 167 |

## Verification scope

The finite arguments and the geometric examples use exact checks. General results are proved in the manuscript. The scripts do not prove the unrestricted existence statement or formalize these arguments in Lean. The LaTeX file contains its own references and TikZ diagrams. To rebuild the article, extract the single source file from the archive and run `pdflatex -halt-on-error -interaction=nonstopmode fan-patches.tex` three times in the extraction directory.

Nazeeh Abdul-Hadi developed and directed the research framework. OpenAI Codex contributed the arguments, constructions, programs, figures and manuscript.
