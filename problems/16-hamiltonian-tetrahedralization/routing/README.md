# Verification of the apex and strip theorems

The [apex paper](../noncofacial.pdf) proves the vertex-only result for all convex three-polytopes of maximum degree at most four, including nonsimplicial ones. The [strip paper](../pentagonal-strips.pdf) identifies what a traversal can prescribe at the boundary of a particular region. Both papers use the given coordinates. Unless a section theorem says otherwise, a local port is a specified **triangular face**, including its three vertices. The two tetrahedra on opposite sides of that face are allowed to change.

## What is established

* Theorem 1.2 of the apex paper applies to every subset of at least two vertices. There are at least two choices of apex in the subset for which its members noncofacial with that apex lie in at most one component of the graph induced by **all** such noncofacial vertices. With the whole vertex set, this removes the connectedness hypothesis in the earlier degree-four argument.
* For greater degrees see Theorem 1.3. Among the noncofacial vertices call those of degree at least five high. Every component induced by the others must contain a degree-three vertex or one incident only with triangular facets. Under this condition independence of the high vertices suffices. A forest also suffices when there is no true chord of the rim. In the latter case a nonempty interior gives a cycle.
* Theorem 1.1 of the strip paper requires the disk (1) with exposed spokes. Eight pairs work unconditionally. All ten work for a convex projected rim or in general position. Corollary 4.2 prescribes any two contacts through a true-edge pentagonal section with triangular nonbase facets and a path of off-base vertices of degree four except for one of degree five. The host needs an interval triangulating the pyramid on the section with the five lateral triangles preserved.
* In the aligned family of Theorem 1.2, two pairs are impossible **in every filling of the fixed local shell**. Two other pairs each force a unique filling, and those two fillings have no common cell. The enclosing polytope itself has an explicit Hamiltonian path. Freezing the shell would change the question in [TOPP 29](https://topp.openproblem.net/p29).

The arguments are mathematical proofs. The following checks make individual claims reproducible. No enumeration is used to pass from small orders to all orders.

## Exact geometry

Run from this directory with Python 3 and assertions enabled.

```sh
python3 verify.py
```

[The checker](verify.py) clears denominators and tests supporting planes, orientations, affine circuits, signed face chains, volumes and face adjacency. For Example 4.3 it checks the ten vertices, two quadrilateral facets, failure of the indicated cone and the replacement cycle of thirteen cells. In the strip examples the search starts from the actual oriented boundary. It chooses a missing face and branches over all compatible cells on the required side. Every possible completion contains the cell selected by one such branch. The two fixed exterior cells are kept in the intersection tests. The recursion does not use the paper's Catalan classification. For each completed mesh the dual search records one success per attainable pair, irrespective of the number of orders.

In the table the ten entries are in lexicographic order on pairs of the ports α, β, γ, δ, ε. The length is the number of interior sites in the strip.

| Length | Local fillings | Counts by pair |
| ---: | ---: | --- |
| 2 | 8 | 2, 1, 3, 3, 3, 0, 0, 5, 5, 1 |
| 3 | 23 | 4, 1, 6, 7, 5, 0, 0, 11, 10, 1 |
| 4 | 70 | 8, 1, 15, 16, 9, 0, 0, 25, 24, 1 |
| 5 | 222 | 16, 1, 38, 40, 17, 0, 0, 62, 60, 1 |
| 6 | 726 | 32, 1, 99, 102, 33, 0, 0, 158, 155, 1 |

The checker also verifies the facets and whole-polytope traversal at lengths 8 and 15. The two zeros concern βδ and βε. The unit counts for αγ and δε concern disjoint meshes. Theorem 6.1 gives the full table for arbitrary length.

## Graph check

[radial.cpp](radial.cpp) reads ASCII rotations from [plantri](https://users.cecs.anu.edu.au/~bdm/plantri/). With the executable on the search path, run

```sh
c++ -std=c++17 -O2 -Wall -Wextra radial.cpp -o radial
for n in 4 5 6 7 8 9 10 11
do
    plantri -pc3a "$n" | ./radial || exit 1
done
```

The respective totals checked were 1, 2, 7, 34, 257, 2,606, 32,300 and 440,564 maps. For each possible last vertex the program repeatedly deletes an eligible vertex other than the last one. Components are always computed in the original noncofacial graph for the candidate apex. Eligibility persists under passage to a smaller subset containing that apex. Thus the first deletion from any given subset supplies a choice distinct from any designated member kept last. Applying this with each possible last member proves the two-choice property on the input. The checker reconstructs facets from the rotations and does not use the radial six-cycle argument.

## Lean 4 and independent review

The [Lean directory](../lean/README.md) gives the commands and precise scope of the formal checks. The general geometric and planar proofs, the coloring theorem and the counting bijection remain written mathematics.

Separate fresh-context Codex reviews examined the six-cycle exchanges, the coloring and attachment argument, the ladder reductions, the aligned family and both manuscripts. The reviews led to an explicit chordlessness hypothesis for the path corollary, a check of both exceptional short-ladder configurations and a sharper enumeration. A separate review compared the Catalan construction to direct shell enumeration through length six. These checks are internal and have not undergone journal peer review.

Nazeeh Abdul-Hadi selected the unrestricted problem, set the exact vertex-only and all-fillings requirements and directed the investigation of prescribed contacts. OpenAI Codex developed and wrote the mathematical arguments, verification code and manuscripts. The contribution statements in each paper specify the scope.

## Rebuilding the papers

Each archive contains one standalone `amsart` source. The diagrams and references are embedded. From the problem directory, with TeX Live including TikZ installed, run

```sh
set -e
for paper in noncofacial pentagonal-strips
do
    dir=$(mktemp -d)
    tar -xzf "$paper-arxiv.tar.gz" -C "$dir"
    cmp "$paper.tex" "$dir/$paper.tex"
    (
        cd "$dir"
        export SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1
        for pass in 1 2 3
        do
            pdflatex -shell-restricted -halt-on-error -interaction=nonstopmode "$paper.tex"
        done
        pdfinfo "$paper.pdf"
    )
done
```

The PDF files were built from fresh extractions with TeX Live 2026. The final logs had no warnings or overfull or underfull boxes. All ten and thirteen pages respectively were rendered and visually inspected.

## Remaining problem

The separation theorem controls connectivity and leaves the degrees inside a piece unrestricted. For instance a simplicial minimum-degree-five core can leave every interior site high with cycles among them. The strip theorem cannot force such a core to decompose into path regions, and the aligned family rules out arbitrary local endpoint choices in general. A universal construction must still deal with these configurations or coordinate boundary changes across regions. A negative answer requires one whole polytope with every admissible tetrahedralization excluded.
