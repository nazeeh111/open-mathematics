# One tetrahedralization for three pairs of end faces

[Paper](../three-turns.pdf) · [LaTeX](../three-turns.tex) · [arXiv source](../three-turns-arxiv.tar.gz) · [Reader’s guide](../guide.md)

Fix a triangular facet of a convex polytope and stack an apex strictly beyond it. Each pair of the three new triangular faces specifies an entrance and an exit. The problem here is to choose the tetrahedra **once**, allowing a different path for each pair.

For 207 specified non-Hamiltonian cubic boundary duals the answer is positive for every one of 10,252 openings, with at most two disjoint local changes from the original cone. Four old cells can be necessary. All signs refer to the given realization. The paper treats arbitrary polygonal facets away from the triangular opening. The same change bounds hold for every triangular opening after expanding any matching of links into odd strips of arbitrary lengths. The opening may be in a strip.

The exact uniform one-change counts are **10,210 of 10,252 original openings** and **15,336 of 15,378 marked links**. The first guarantee allows all odd expansions away from the opening. The second treats every opening in a strip on that link and arbitrary other disjoint odd expansions. Each of the 42 exceptional marked links already fails somewhere with three columns and no other strip. [TOPP 29](https://topp.openproblem.net/p29) remains open.

## Reproduce the checks

Run from this directory with Python 3.10 or later, assertions enabled, and a C++17 compiler. Only the standard library is required. The data are included here.

~~~sh
python3 -B positive.py
python3 -B expansion.py
python3 -B inside.py
python3 -B uniform.py
python3 -B replay-strips.py
out=$(mktemp -d)
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic negative.cc -o "$out/negative"
"$out/negative" catalogue.txt single.txt
python3 -B check-transitions.py catalogue.txt --list --mesh
python3 -B generate-transitions.py . | cmp - transitions.json
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic check-modified.cc -o "$out/modified"
python3 -B check-modified.py catalogue.txt "$out/modified"
python3 -B check-seven.py catalogue.txt --exhaustive
python3 -B check-free.py catalogue.txt
python3 -B old_loss.py catalogue.txt
python3 -B count_minima.py catalogue.txt
python3 -B verify-example.py
python3 -B global_loss.py
~~~

* [positive.py](positive.py) follows the cycles and checks the exact turn, the omissions, and the one-change criteria. The 30,756 individual turns split into 23,661 ring cases and 7,095 density witnesses. For all three together, 7,101 rings and 3,109 density witnesses leave 42 openings for the next test.
* [expansion.py](expansion.py) keeps the safeguards needed when a matched set of sides is expanded into arbitrarily long odd strips away from the opening. For the three turns together this leaves 84 cases, including all 42 above. It checks 2,375 candidate choices and uses 566 forced additions. The angular argument is in the paper.
* [inside.py](inside.py) treats an opening in a strip. An exterior path test works on 15,218 of 15,378 links. For the other 160 it uses eight short templates per link, covering both rows and all positions. A first density test handles all eight positions at 65 of these links. The additional certificates finish the count.
* [uniform.py](uniform.py) verifies the one-change guarantees across all odd expansions. The angle test and the expanding ring recover 13 and 29 of the original 84, respectively. Inside strips, 118 of the 160 links pass all eight tests after these and the further single-change checks. It verifies that the remaining 42 links are exactly the negative list and the moving examples.
* [check-transitions.py](check-transitions.py) enumerates matchings at these 42 width-three openings. For 30, a formal single change never works in general position. For each of the other twelve, the minimum changes from two to one on moving the apex while fixing the rest of the solid. The option `--mesh` checks actual tetrahedra, contacts, volumes and intersections at the exact threshold as well as on both sides.
* [check-modified.cc](check-modified.cc) provides a separate enumeration after each of the 3,219 formal strict flips. It recovers the same 76 common candidates. [generate-transitions.py](generate-transitions.py) recreates the twelve coordinate examples and path words. The proof checks the resulting data directly.
* [negative.cc](negative.cc) checks the single-omission table exhaustively. It counts 581,683 perfect matchings of the original graphs, none with a connected complement, and 4,956,214 on deleting closed neighborhoods. There are 460,370 one-omission cycles and 909,644 distinct triples of opening, turn and omitted node. For 35 openings there is no single strict flip serving every turn. Append `--list` to print the exact number of candidate links at every opening.

* [check-seven.py](check-seven.py) fixes a separate base polytope for each of the seven exceptional openings with at least one candidate. The apex moves through a single coplanarity. The program tests all 516 possible formal changes at those openings, the 71 candidates, and 84 explicit marked orders. It uses [singular.json](singular.json). [check-free.py](check-free.py) reads [all-free.json](all-free.json) to certify the opposite extreme when the base is allowed to vary. The interpolation between counts is a written proof.
* [old_loss.py](old_loss.py) gives the moving-apex example at order 48, record 36070, opening 17. It tests all one-, two- and three-cell possibilities needed for the lower bound. [count_minima.py](count_minima.py) enumerates four-cell replacements and constructs every minimizing filling on the closed left interval. [verify-example.py](verify-example.py) reads [example.txt](example.txt) and [coord-3.txt](coord-3.txt) and checks all three paths directly in each of four meshes, including at the exact transition. It verifies 1,176 pairwise intersections per mesh.
* [global_loss.py](global_loss.py) independently enumerates replacements starting from the entire vertex set, using signed circuits for compatibility. It checks volumes, counts all three pairs and obtains the same 342 distinct minimizing meshes at the left endpoint and the exact transition. The unique minimizer at the right endpoint uses a tetrahedron that disappears at the transition.

## Input conventions

[catalogue.txt](catalogue.txt) is identical to [the earlier catalogue](https://github.com/nazeeh111/open-mathematics/blob/b76fb27e476c71fc59e0e06c37432593bc4bb168/problems/16-hamiltonian-tetrahedralization/ladders/catalogue.txt). The rotation systems come from [Brendan McKay’s plane graph data](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html), used under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [source comparison](../ladders/README.md#data-and-regeneration) gives the original record and numbering conventions. There is no claim of completeness beyond the supplied 207 graphs.

Each catalogue row gives a local record number, dual order, and three neighbors per node in cyclic order. Number the sites by walking the faces, scanning nodes in increasing order and then their neighbors in the given order. Continue each directed link at its destination by the cyclic successor of the incoming neighbor. Number the sides by scanning the same rows and accepting each link from its lower-numbered node. Nodes, sites and sides start at zero.

[single.txt](single.txt) contains a record number, order and increasing list of cycle words. Bit zero is the least significant bit. Cross a side precisely when its two sites have different bits. [strips.txt](strips.txt) starts each row with the record number, order and opening node. Each subsequent group has two side indices, equal for a singleton, and three cycle words. The unused link at the opening follows neighbor order. The checker recovers every omission, every used port and its group, and the conditions preventing the two incorrect transfers in the paper.

For a link to be expanded, [exteriors.txt](exteriors.txt) adds cycle words with one omitted node. A word may supply two components. [templates.txt](templates.txt) identifies a record, order, link and template width, followed by one-omission words in the new numbering. [interior.txt](interior.txt) adds the opening, the extra link (−1 for the main test) and test type to the same four fields. Type 1 supplies more single-omission words and type 2 supplies groups of five integers as in `strips.txt`. The paper explains how the four cases with extra links cover every remaining matching.

### The exact one-change count

[spokes.txt](spokes.txt) and [passages.txt](passages.txt) start with record, order, link, width and opening. In the first file, link −1 and width 1 mean an original opening. The sixth field identifies a four-sector site and the remaining words give spanning pairs of cycles. In the second file, the next two fields supply an extra link and a four-sector site in template numbering, or two minus ones. Each remaining group of four fields gives a side and three cycle words. Side −1 uses three Hamiltonian cycles and no change.

[empty.txt](empty.txt) identifies 30 openings by the same five labels, in the same order as the arrays named `key` in [transitions.json](transitions.json). For the twelve openings there, the integer triples under `cap` give spatial sites $(x_i,y_i,1)/(2^{20}-h_i)$. The apex moves as $(s/2^{15},0,0)$ for $-1\le s\le 1$. The aligned triple, changing side and candidate list use the expanded site labels. The three words under `one` certify a common single change on the right. The first two entries of `two` give the expanded side indices of the two changes, followed by their three cycle words.

## Independent replay of odd strip expansions

Run this command with Python 3.10 or later and assertions enabled.

```sh
python3 -B replay-strips.py
```

The script reads the fixed catalogue and `strips.txt`. It reconstructs the triangular sphere, traces every specified cycle, and verifies that the chosen supports avoid the opening, are disjoint and have the required pairs of exits. It checks both restrictions needed to lift a fully visited pair. The diagram of the two failures can be replayed directly from words 3941944 and 4874838 in record 427 of order 44.

There is also a second proof by exhaustive search that the charges cannot block every selection. For each opening, suppose every selection has at least one blocked side. Each blocked side can be charged to one eligible endpoint. Associate a Boolean variable to each possible charge. A selection of one or two sides gives a clause containing all the charges on those sides. A true variable rules out the reverse charge and every nonconsecutive charge at the same site. Branch on one true variable of a shortest clause, erase all clauses already met and remove the forbidden variables from those remaining. An empty clause rejects that branch. For every opening the search rejects all branches. The geometric reason why each blocked side must have such a charge is proved in the paper.

For an additional test, each selection is expanded using one deterministic matching, with lengths drawn from 3, 5, 7 and 9. The same replacements serve all three requested turns. The script reconstructs tetrahedra by vertex labels and follows the resulting cycles, checking every shared triangle and both contacts at the opening. The 84 openings have 2,375 selections and 7,125 turns, giving 1,916,226 visits. This last test checks incidences. The argument for all matching choices, all odd lengths and the metric availability of the changes is in the paper.

## Lean 4

[ThreeTurnCharges.lean](../lean/ThreeTurnCharges.lean) proves the inference from charge constraints. [ThreeTurnChargeCatalogue.lean](../lean/ThreeTurnChargeCatalogue.lean) applies it to the encoded selections at the 84 original openings. [InteriorCatalogue.lean](../lean/InteriorCatalogue.lean) checks the 350 primary tables and four further type-2 cases, with the additional geometric counting hypothesis for the two dense configurations. [InteriorIndividual.lean](../lean/InteriorIndividual.lean) covers six individual angle tests. See [the verification notes](../lean/README.md) for regeneration and compilation. The geometric bounds on charges, the link between each rotation system and the encoded lists, and the cycles themselves are separate obligations.

## Scope

The computations certify finite hypotheses. The proofs for every realization and unbounded strip length use the angles, the local geometry and the lifting argument. Failure of a common one-change test does not prevent a mesh with a Hamiltonian path.

Nazeeh Abdul-Hadi developed the research framework, selected the problem and directed the exact-geometry and verification work. OpenAI Codex developed the arguments, programs, manuscript and internal checks. No external peer review is claimed.
