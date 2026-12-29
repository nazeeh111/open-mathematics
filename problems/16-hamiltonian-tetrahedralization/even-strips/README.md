# Even strips and prescribed end faces in Hamiltonian tetrahedralizations

[Preprint](../even-strips.pdf) · [LaTeX](../even-strips.tex) · [arXiv source archive](../even-strips-arxiv.tar.gz)

A vertex is stacked beyond one triangular facet of a convex three-polytope. We ask for a path through all cells of a vertex-only tetrahedralization, crossing triangular faces between consecutive cells. Which pairs of the three new facets can serve as the two contacts? A common mesh must support a path for each pair.

Start with one of 207 specified boundary triangulations. Replace matched pairs of triangles with two-row strips of arbitrary lengths. The opening is the triangular facet used for stacking. If $q$ strips have even lengths, at most $q+1$ disjoint changes serve a prescribed pair, at any opening. The actual realization may have polygonal facets.

For a common mesh, set aside the strip containing the opening. If the opening belongs to no strip, set aside one even strip if present. Count the remaining even strips as $r$. When $r=0$, at most three changes suffice even with coplanarities. In general position, if the remaining even strips have lengths at least ten, at most $3+4r$ strict flips suffice. The paper gives further conditions for shorter strips and coplanarities.

## Reproducibility

Use Python 3.10 or newer with assertions enabled and a C++17 compiler. All programs use only their standard libraries. From this directory run

```sh
python3 -B mixed.py
python3 -B supports.py
python3 -B four.py
python3 -B local-strips.py
python3 -B inverse.py
python3 -B eight-window.py
python3 -B even_windows.py
python3 -B turns.py
out=$(mktemp -d)
c++ -O3 -std=c++17 -Wall -Wextra -Wpedantic -Werror row_templates.cc -o "$out/rows"
"$out/rows"
```

The tests leave their inputs unchanged. The compiled reader is in the temporary directory. The only files needed from outside this folder are [verify.py](../ladders/verify.py) and [masks.txt.gz](../ladders/masks.txt.gz) for the single-turn tests inside strips. If testing an isolated copy, supply the directory containing those two files as the sole argument to `turns.py`. [Pinned inputs](https://github.com/nazeeh111/open-mathematics/tree/a3034ceb11ba777549a61738f2fe78e13ea7137a/problems/16-hamiltonian-tetrahedralization/ladders) are from the preceding paper on two-cycle factors.

- [mixed.py](mixed.py) verifies the finite choice for each of 30,756 turns. In 30,754 cases every matching either captures a single omission or leaves an adequate ring untouched. For the two exceptions, each possible matching defeating both conditions must contain four specified links. The checker tests 25 possible even links for each exceptional turn. Restoring two missing nodes uses the fact that the relevant two matched pairs are distinct.
- [supports.py](supports.py) verifies the old-cycle conditions used for a common mesh. It tests single candidates by counting sides on subsets of sites. For the remaining 84 openings it checks 2,375 choices, each with three cycles, and excludes simultaneous blocking by directly searching the charge clauses.
- [four.py](four.py) treats the local replacement of four consecutive columns. Among the 32,768 choices of determinant signs, 148 pass the necessary identities. Five flip lists and their symmetries cover all 148. The two lists of three flips cover 100 patterns and the others cover the remaining 48. The program checks all inputs and outputs of the flips and traces all five kinds of visit on the resulting cells. It makes no realizability assumption about the sign assignments.
- [local-strips.py](local-strips.py) constructs two exact realizations with six columns in the order-48 record 36070, opening 17. In the first, the apex and the chain lie in a common plane. In the second, the four internal columns support a sequence of three strict flips. In both realizations a single exterior flip gives all three requested marked walks. Exact checks cover all six global walks and all 5,076 unordered cell pairs of the three tested meshes.
- [inverse.py](inverse.py) checks exact coordinates for a ten-column strip, including every four-point determinant. The least number of strict flips that makes any internal even group simulate a column is four. For forward flips only it is six. The search uses the full eight-column interior and checks each four-column possibility separately.
- [eight-window.py](eight-window.py) tests a seven-site sphere outside the catalogue, with fourteen vertices on the expanded polytope before stacking. Changing the sign of a single four-point determinant changes whether any internal even group works in a strip of length eight. For the successful case the script reconstructs all nine simulations of the six-column interior.
- [even_windows.py](even_windows.py) checks which of the 15,378 possible marked links have an exterior solution valid for every even length. The 12,595 successful links need at most one change beyond any simulations in the other strips. For the remaining 2,783 it requires both short templates.
- [row_templates.cc](row_templates.cc) replays the short-template words, all exterior matching tests at the selected sides and the angle constraints. On 22,264 short-template openings the bounds of zero through three further changes apply to 9,008, 8,824, 4,383 and 49 openings. It also checks 485 alternative choices for four odd template openings. For an old opening and one distinguished exterior even strip, the same reader checks all 732,288 cases on 15,378 two-column templates. The bounds of zero through three further changes cover 629,644, 100,615, 1,867 and 162 openings, respectively.
- [turns.py](turns.py) tests one prescribed turn inside any strip. The eight tests per link give 123,024 requests per parity. The counts by number of exterior omissions, from zero through two, are 78,773, 44,165 and 86 for even length and 23,860, 99,158 and 6 for odd length. The six exceptional odd tests include 140 choices of an even exterior link.

The [sphere reader](positive.py) and [exact geometry routines](exact.py) are adapted from the companion [One tetrahedralization for three pairs of end faces](../three-turns/).

## Data and notation

The files [catalogue.txt](catalogue.txt), [single.txt](single.txt), [strips.txt](strips.txt) and [coord-3.txt](coord-3.txt) are unchanged copies of the corresponding companion inputs. The plane graph rotations are from [Brendan McKay's plane graph collection](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html), used under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). They are the labelled, zero-based rotation systems in [the earlier catalogue](https://github.com/nazeeh111/open-mathematics/blob/b76fb27e476c71fc59e0e06c37432593bc4bb168/problems/16-hamiltonian-tetrahedralization/ladders/catalogue.txt). [Record numbering and provenance](../ladders/README.md#data-and-regeneration) describe the conversion. No claim of completeness beyond the supplied records is needed.

A row of the catalogue contains a record label, the number of triangles and three cyclically ordered neighbors per triangle. The triangle labels start at zero. Walk the directed links in input order. At each arrival continue along the cyclic successor of the incoming neighbor. The orbits, in order of discovery from zero, are the sites. Number the sides in input order by accepting each link at its smaller endpoint.

A row of `single.txt` gives the record label, order and a list of integer color words. A word colors each site by its bit at that index, least significant bit first. Select the links between triangles whose common side has differently colored endpoints. The verifier checks directly for one cycle and exactly one missing triangle.

In `strips.txt`, the row begins with the record label, order and opening node. Each remaining group of five numbers contains two side labels and three words. Equal side labels indicate one selected side. The unused link at the opening follows the input order.

The files for openings inside strips use the same rotations and color convention. The additional words in [ends.txt](ends.txt) are grouped by record, as in `single.txt`. In [short.txt](short.txt) a row names the record, order, old link, width, four methods in order of opening, and a list of color words. In [moves.txt](moves.txt) each row starts with the zero-based template row, opening and number of selections. A selection lists its size, the selected side indices, and three lists of words prefixed by their lengths. [odd-extra.txt](odd-extra.txt) has the same format for the three odd templates identified in the paper.

For the old openings, [outside.txt](outside.txt) lists the record, order and distinguished link. These entries are followed by one method per old opening, skipping the two nodes of the distinguished link and using increasing order, then a list of primary words. Each template uses two columns, with new site and side numbers. [beside.txt](beside.txt) follows the format of `moves.txt` with zero-based template row numbers in `outside.txt`. Its 2,029 rows contain 38,612 singletons, 103,927 pairs and 593 triples of sides. For each of the three turns, the word can be chosen after seeing which links incident with the selected supports are expanded.

The coordinates in `coord-3.txt` are integer triples, in site order, followed by the apex. The examples retain every old coordinate exactly. The six-column additions use a common positive denominator. Determinants are computed after clearing it. The reader also verifies that the required new facets and all surviving old facets are strictly supporting.

## Scope

The common-mesh result can leave a gap when two even strips fail the simulation test, or when one fails it and the opening lies in another strip. The negative example concerns remeshing one fixed strip. It leaves open the choice of visits outside it. The universal [TOPP 29 problem](https://topp.openproblem.net/p29) remains open.
