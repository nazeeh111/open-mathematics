# Parallel paths in plane duals and marked tetrahedralizations

[Preprint](../parallel-passages.pdf) · [LaTeX](../parallel-passages.tex) · [Single-source arXiv archive](../parallel-passages-arxiv.tar.gz) · [Lean scope](../lean/README.md#parallel-paths-and-marked-insertion)

Theorem 1.1 concerns a triangular rim, a specified turn and a disjoint target triangle. Extremal distances fix the directions of a set of edges. The sites outside the resulting set must induce a forest. The proof leaves a possible exception for one type of component at a corner of degree four. The criterion also requires true spokes at the loose sites and no collinear triple in the projection. Corollary 6.3 permits alignments subject to its hypotheses. An internal replacement uses the two faces required by the host traversal, and the parallel matching supplies their order. The hypotheses and the distinction between these results and unrestricted [TOPP 29](https://topp.openproblem.net/p29) are essential.

## The exact example and local orders

Run from this directory with Python 3.10 or later and assertions enabled.

```sh
out=$(mktemp -d)
python3 -B build.py > "$out/example.json"
cmp example.json "$out/example.json"
python3 -B check.py
python3 -B caps.py
```

[build.py](build.py) uses the drawing and lifting routines from [the earlier ladder construction](../ladders/examples.py). The only seed is the first line of [catalogue.txt](../ladders/catalogue.txt), record 18 of order 42. In [example.json](example.json), each point is a homogeneous integer row. Divide its first three entries by its positive fourth entry. Sites 0 through 22 form the child, and the apex is 23. The remaining sites are the tips in the host. The three tetrahedra of `host` are listed in order. The list `path` is the claimed traversal of the whole hull, with 42 cells replacing the middle one. The numbers in `order` name nodes of the seed graph. The single flip replaces nodes 7 and 8 together.

[check.py](check.py) reads the coordinates and rotation independently of the builder. It verifies the triangular sphere, enumerates the 757 complementary perfect matchings, checks the extremal potential and the marked contacts, and finds the two components of the loose forest. It recomputes supporting planes, extremality of the listed sites, and the full hull's 47 facets, including one quadrilateral. It tests volumes, boundary triangles, all pairs of cells by signed affine dependences, and all consecutive contacts. The original cone fails this turn for the specified triangulation of the quadrilateral. The final path on 44 cells verifies the original face-to-face and vertex-only requirements for these 26 points. A broken slit, a duplicate cell and a nonadjacent order are negative controls.

[caps.py](caps.py) enumerates the five pentagon and fourteen hexagon triangulations before the ear exclusions. It checks all surviving rows of Table 1 and reads the seven lettered cell orders directly from the LaTeX. For lengths 2 through 9 it checks 104 ordinary orders and 164 orders in cases I and II, including both directions of the detour at the four-star. These tests check incidences, required faces, boundary preservation and use of cells. The proof of geometric validity and the treatment of arbitrary lengths are mathematical arguments in Section 5.

## Reproducing Table 2

Use [plantri 5.8](https://users.cecs.anu.edu.au/~bdm/plantri/) and a C++17 compiler with GCC or Clang builtins. Keep assertions enabled.

```sh
out=$(mktemp -d)
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -Werror census.cpp -o "$out/census"
for n in 6 7 8 9 10 11 12 13 14
do
  plantri -c4a "$n" || exit 1
done > "$out/maps.txt"
"$out/census" < "$out/maps.txt" > "$out/small.txt"
"$out/census" catalogue < ../ladders/catalogue.txt > "$out/catalogue.txt"
cmp small.txt "$out/small.txt"
cmp catalogue.txt "$out/catalogue.txt"
```

The SHA-256 digest of the concatenated rotations is `d9bc97176a15c4241c4f578ef4b0b78bd8f411c4c8d73a6c2ef46e844c0d527b`. In default mode [census.cpp](census.cpp) reads primal rotations, taking the first face obtained by scanning in the given order with the least site first. In catalogue mode it reads the earlier [207 cubic rotations and their labels](../ladders/README.md#data-and-regeneration) and takes every triangle in the corresponding sphere as a root. The input selection is fixed. No completeness claim about the catalogue is required.

| Input | Maps | Individual queries | Marked turns | All sites tight | Graph criterion | Forest alone |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [First triangle](small.txt) | 1,800 | 136,278 | 5,400 | 857 | 5,026 | 5,026 |
| [All triangles](catalogue.txt) | 207 | 2,224,272 | 30,756 | 0 | 2,627 | 2,627 |

A query fixes a turn, an orientation and a target disjoint in sites. The sign implements the two orientations. The counts in the last three columns concern turns admitting at least one successful query. The last two counts need not agree query by query. The program tests the graph conditions only. It cannot infer the geometric conditions from rotations.

On the smaller inputs there is a second check of Theorem 2.6. Keep the parity of the optimal potential on the specified sites and try all binary extensions until the mixed edges give a single dominating cycle through both faces. Orient its two arcs toward the target, integrate the new flow relative to the doubled reference path, and check all forced values and the extremal bound. All 136,278 queries have witnesses, found after 1,970,991 candidate tests. The last two output columns are zero in catalogue mode because this second check is disabled there.

## Provenance and verification limits

The disk linkage theorem used in the dominating-cycle argument is [Gu, Theorem 3.1](https://hexagonmath.org/2612.01537v2). The marked forest construction is independent of it. The [formal proofs](../lean/README.md#parallel-paths-and-marked-insertion) include a geometric insertion theorem with two input meshes and exposed interfaces. They leave the construction of the inputs from the graph criteria to the written argument.

Nazeeh Abdul-Hadi designed the research framework, selected the problem, directed the geometric and gluing requirements and specified the verification and publication standards. OpenAI Codex contributed to the proof, example construction, programs, Lean formalization and writing. Separate Codex checks were internal. No external peer review or arXiv submission is claimed.
