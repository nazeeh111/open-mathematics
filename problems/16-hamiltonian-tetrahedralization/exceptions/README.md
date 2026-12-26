# Two exceptional adjacencies

[Preprint](../two-exceptions.pdf) · [LaTeX](../two-exceptions.tex) · [Submission package](../two-exceptions-arxiv.tar.gz) · [Lean scope](../lean/README.md#two-exceptional-adjacencies)

The input to the theorem is a simple sphere triangulation with black and white triangular faces. Exactly one edge has two black owners and one has two white owners. A cycle in the dual can use both exceptional edges and continue across either pair of opposite sides at one designated edge. The result also gives marked insertions at certain sections of a convex polytope. TOPP 29 remains open for arbitrary polytopes.

## Replay the examples

Run in this directory with Python 3.10 or later and assertions enabled. The Python files use the standard library. The geometry replay imports [the determinant and circuit tests](../attachments/check.py) and [the solid checker](../crossings/solid.py) from this project.

```sh
python3 states.py
scratch=$(mktemp)
python3 make.py > "$scratch"
cmp "$scratch" meshes.json
python3 verify.py
```

The numbers in `states.py` are zero-based. Each triple is a face in a consistently oriented sphere. The two tips are the third sites of the white triangles incident with the designated edge. Boundary sides are numbered along the printed ring. For each admissible pair of **used** sides, the five numbers are the number of ordered pairs of states, the minimum free odd cycle count, the signed leading coefficient with the first tip counterclockwise, the number of pairs with a forest, and the number with just one cycle surrounding the digon. The final sequence lists the face indices in a Hamiltonian cycle.

For the eight-site sphere, sides 0 and 2 have two ordered pairs, both with one winding cycle in the opposite sides. The ten-site disk has path counts 2, 2, 0, 0, 2, 2 for the six contact pairs in lexicographic order. This last count comes from a separate search over vertex sequences in `verify.py`. These are tests of the graph construction. Failure for one contact pair on the graph does not exclude other tetrahedralizations.

Each entry in [meshes.json](meshes.json) gives homogeneous integer `rows` with positive last coordinate. The rows before `pole` form the added polytope. The first `cap` faces of `cycle` triangulate the section. The final three rows are the host apex and two vertices beyond the marked lateral triangles. The two end cells of `old` are retained in `new`. The cells strictly between them constitute the replaced interval. The square examples use 1, 6 or 12 bands and the same diagonal for both opposite requests.

The checker recomputes the exceptional edges' parity, the interval deletions, the two marked faces, true edges of the section and its plane separation. It checks all cell intersections, nonzero determinants, support planes, exact volume and whole-face steps in every reported old and new order and the derived pulls. It uses neither the incidence code nor a prescribed sequence of flips. All fourteen insertions and 56 pulls were checked. The largest two insertions produce 100 cells on 55 vertices. The final example with a diagonal on the cutting plane is checked separately, including the failed flat cone and the repaired full path of six tetrahedra.

## Reproduce the graph comparisons

Use [plantri 5.8](https://users.cecs.anu.edu.au/~bdm/plantri/) on the search path and a C++17 compiler with assertions enabled. The ASCII input to the C++ program must be plantri output for simple triangulations on 4 to 23 sites. The incidence program expects sphere triangulations without separating triangles. These commands use Bash.

```bash
set -eo pipefail
work=$(mktemp -d)
c++ -std=c++17 -Wall -Wextra -pedantic -O2 cycle.cpp -o "$work/cycle"
for n in {4..13}; do plantri -a "$n"; done | "$work/cycle"
for n in {6..14}; do plantri -ac4 "$n"; done > "$work/maps"
"$work/cycle" < "$work/maps"
python3 catalog.py < "$work/maps"
```

The two input ranges overlap. In each run we test every edge pair whose symmetric difference of ends equals the odd-degree set. [cycle.cpp](cycle.cpp) searches the cubic dual directly for a spanning path outside the two designated triangles. It requires the other exceptional edge in the path. It stops at a witness in each test.

| Input spheres | Spheres read | Eligible | Unordered pairs | Opposite passages |
| --- | ---: | ---: | ---: | ---: |
| Simple, orders 4–13 | 58,716 | 2,782 | 3,773 | 15,092 |
| 4-connected, orders 6–14 | 1,800 | 632 | 1,093 | 4,372 |

For the second row [catalog.py](catalog.py) uses [states.py](states.py). The program orients each incidence factor, sums every coefficient by second matching, checks polynomial cancellation for each excluded second matching, verifies the predicted leading degree and sign, and extracts cycles. The computation normalizes both the arrow signs and the circulation weights when the orientation at the first tip is reversed.

```text
adjacent 2540
eligible 632
excluded_groups 360
forests 10492
need_winding 376
one_winding 2098
opposite 4372
ordered 2186
pairs 13332
positive_degree 814
read 1800
```

Here `ordered` counts designations of an exceptional edge. The next level consists of contact requests, with 4,372 opposite and 2,540 additional adjacent choices. Of those requests, 376 have zero forest pairs and 814 have a positive minimum free odd cycle count. For all 360 excluded second matchings every coefficient sums to zero. The counts `forests`, `one_winding` and `pairs` refer to individual ordered matching pairs. These finite checks are supplementary. The graph and geometric theorems use no catalog bound.

## Contributions and scope

Nazeeh Abdul-Hadi designed and developed the research framework, selected the problem, directed the work and specified the verification requirements. OpenAI Codex contributed to the proof, computation, formalization and writing. Fresh Codex sessions checked the graph proofs internally. This is an author preprint. The [Lean module](../lean/PairBalance.lean) treats the integer coefficient and counting arguments. Topological and geometric proofs are in the paper.
