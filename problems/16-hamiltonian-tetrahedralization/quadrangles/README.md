# Four-cycle cuts and Hamiltonian tetrahedralizations

[Preprint](../four-cycle-cuts.pdf) · [Source](../four-cycle-cuts.tex) · [Single-source archive](../four-cycle-cuts-arxiv.tar.gz) · [Lean verification scope](../lean/README.md#four-cycle-cuts-and-the-choice-of-an-apex)

The two finite tests in the paper cover convex three-polytopes with at most 21 vertices in their given coordinates, including arbitrary polygonal facets. The marked result counts the vertices of the piece being attached before adjoining the apex. The geometric reduction and the charging argument are in the paper. The programs work on abstract embedded graphs, except for the separate 18-point example.

## Reproducing the calculation

Run in this directory with Python 3.10 or later, assertions enabled. The following commands need only the Python standard library. The builder also reads [the project's coordinate construction](../ladders/examples.py).

```sh
python3 -B check.py
python3 -B threshold.py
python3 -B build.py | cmp - example.json
python3 -B census.py --repairs
```

[check.py](check.py) reads the exact integer homogeneous coordinates, facets and cells in [example.json](example.json) independently of the builder. It verifies the original mesh, the inserted portion and the full new mesh. It checks the two visits with nine and ten tetrahedra, the unchanged external contacts and the flat and strict exchanges. In particular it checks all 378 pairs of cells in the final 28-cell list, compares rational volumes and rejects two damaged lists. It also enumerates all eight requests for each diagonal of the flat face. The impossibility for one pairing concerns the given cone and diagonal.

[threshold.py](threshold.py) uses its own rotation, dual and charge checks. It exhausts the 65,536 normalized colorings of the order-21 example in the paper. All 146 witnesses with at most two omissions have omission sets meeting one chargeable set. The five indicated singleton witnesses suffice if one uses the geometry of extreme sites as well. This distinguishes a limitation of the two local rules from a geometric obstruction.

The last command compares the uncompressed per-order streams in [repairs.txt.gz](repairs.txt.gz) with [census.tsv](census.tsv) and checks each saved list with [repair.py](repair.py). This replays the requests that needed geometric repairs. The following commands also regenerate the input, the direct forest witnesses and the apex trees.

Install [plantri 5.8](https://users.cecs.anu.edu.au/~bdm/plantri/) as `plantri` on the search path, and have a C++20 compiler available as `c++`. With an executable elsewhere use `--plantri /path/to/plantri` for `census.py` and pass the path as the single argument to `crosscheck.py`. The first command below checks selection on all 1,800 input spheres of orders 6 through 14 by vertex deletion. It also tests rejection of incomplete and invalid repair lists. The second and third commands are shorter runs of the two tests. The last does the full calculation in a temporary directory and takes substantially longer.

```sh
python3 -B crosscheck.py
python3 -B census.py --orders 6 9 13 16 18
python3 -B census.py --batch 0
python3 -B census.py
```

The order-21 calculation runs `plantri -c4 21 i/64` for each residue from 0 through 63, comparing each part with [batches.tsv](batches.tsv). The complete order uses their concatenation in residue order. Run `--batch i` to check a single residue. All smaller orders use `plantri -c4 n`. The patch library uses `-c4a` for orders 6 through 11. Reproducing the byte digests requires the generator's labeling and output order. The proof uses the completeness of plantri and its partition into residues. The [published sphere counts](https://oeis.org/A007021) and small independent selection check are additional checks.

## Maps and paths

* [scan.cpp](scan.cpp) reads binary planar code using [map.hpp](map.hpp). It intersects all chordless four-cycles with at least two sites on each side. An empty family gives the whole vertex set. An `F word` record gives a sphere retained for the opening test. A `P p word` record gives a distinguished site where a direct coloring was unavailable. Other distinguished sites have checked two-change colorings. An independent check peels the two monochromatic forests.
* [openings.cpp](openings.cpp) removes all degree-four sites of the `F` maps. It checks the required forest witnesses using component sizes and edge counts. At remaining requests it sends explicit candidate masks to the repair checker. This checker builds the mixed dual directly and tests the obstruction by trying all eligible corners and both ends of every chargeable edge. A proof can use several colorings. A coloring with two omissions must permit both repairs at once.
* [expand.cpp](expand.cpp) fills holes of `P` maps using all patch sizes and rim identifications allowed by the remaining order bound. For each expansion it searches for a tree covering the possible sets of facet diagonals. [proof.hpp](proof.hpp) checks the proposed paths and all required children from the triangle lists. A failed or interrupted search certifies nothing. Trees and direct witnesses are checked as they are generated and regenerated by the full run.
* [census.py](census.py) checks stage counts, correspondence of candidates to certificates and the saved digests. [canonical.cpp](canonical.cpp) is an optional comparison tool. It fixes the distinguished vertex on a pointed input and considers both orientations. It is unnecessary for either proof.

To compare unsplit and split output despite changes in the vertex labels, the following example uses order 16. A successful comparison produces no difference. The sorted records retain multiplicities.

```sh
set -e
set -o pipefail
export LC_ALL=C
work=$(mktemp -d)
c++ -std=c++20 -O3 scan.cpp -o "$work/scan"
c++ -std=c++20 -O3 canonical.cpp -o "$work/canonical"
plantri -c4 16 | "$work/scan" 16 | "$work/canonical" | sort > "$work/all"
for i in $(seq 0 63)
do
    plantri -c4 16 "$i/64" | "$work/scan" 16
done | "$work/canonical" | sort | cmp - "$work/all"
```

## Record conventions

A rotation word lists the neighbors of each site cyclically, separating sites with commas. Letters start with `a` for site 0. A certificate line is `word j k mask ...`. Each decimal mask colors site `i` red if bit `i` is set, with no bit at a removed site. The zero-based face number `j` lists the ordinary triangles first. Scan sites in increasing order and consecutive neighbors in rotation order, accepting a triangle once at its smallest site and skipping all triangles incident with a removed site. Then list the quadrangles in order of the removed sites. Keep the cyclic order supplied by that scan.

Number the sides of a rim by their initial corners in this order. At a triangle, `k` is the corner of the unique minority color. At a quadrangle the request codes are as follows.

| Code | Required visit or visits |
|---|---|
| 0 | 3 to 0 |
| 1 | 1 to 3 |
| 2 | 0 to 1 and 2 to 3 |
| 3 | 2 to 3 |
| 4 | 0 to 2 |
| 5 | 1 to 2 |
| 6 | 0 to 1 |
| 7 | 3 to 0 and 1 to 2 |

At order 21, [third.py](third.py) tries every normalized coloring with three omissions when the initial list fails. The final masks are checked independently by the same repair verifier without any search limit.

The two alternating requests require opposite temporary diagonals in the opened face. This distinguishes a single circuit from two circuits in the connectivity test.

In the ledgers, `triangles` and `squares` count requests, `repair3` and `repair4` count the ones requiring repair lists, and `multi` counts lists using at least one witness with two or more omissions. The `points` column counts distinguished vertices with multiplicity, split between `direct` and `fallback`. Columns `x16` through `x21` count the expanded inputs by final order. Columns `nodes` and `max` give the total and largest decision-tree sizes. The two SHA-256 digests cover the combined `F` and `P` stream in generation order and the corresponding uncompressed repair stream, respectively.
