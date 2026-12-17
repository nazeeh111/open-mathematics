# Two-cycle factors separating the ends of an edge and marked tetrahedralizations

[Preprint](../ladder-passages.pdf) · [LaTeX](../ladder-passages.tex) · [Single-file submission package](../ladder-passages-arxiv.tar.gz) · [Fixed version of the data and code](https://github.com/nazeeh111/open-mathematics/tree/b76fb27e476c71fc59e0e06c37432593bc4bb168/problems/16-hamiltonian-tetrahedralization/ladders)

The graph theorem gives a spanning 2-factor with exactly two cycles separating the ends of any prescribed edge of a cubic bipartite polyhedral graph. Its proof uses [the second hexagon pairing](../hexagonal-cycles.pdf). The geometric problem asks for a path of tetrahedra joined along whole triangular faces, using only the given vertices. At a triangular section the construction retains the two interfaces used by the existing traversal.

The starting surface is a triangulated sphere. Choose edges with at most one in each triangle. Replace each chosen edge by a path of any length at least two and join its new sites to the two opposite sites. This describes a combinatorial type. The new sites are vertices of the actual hull. They are never placed inside an old straight edge.

The marked and unmarked results hold for simplicial realizations with either a cubic bipartite polyhedral starting dual or one of the 207 duals listed here. The unbounded choices of matching and lengths are handled by a proof. A separate result permits an arbitrary starting dual when at most four old triangles are unpaired, and more generally under the subgraph edge bound in Section 7. That section and Section 8 specify the hypotheses for polygonal facets. The marked result for at most four odd-sided facets applies at a true triangular facet. It is a gluing result. None of the negative tests rules out every mesh of a convex polytope. [TOPP 29](https://topp.openproblem.net/p29) remains open.

## Replay the certificates

Run from this directory with Python 3.10 or later, the standard library and assertions enabled. The commands leave the inputs unchanged.

```sh
python3 -B verify.py
python3 -B two_omissions.py
python3 -B examples.py
```

[verify.py](verify.py) computes the faces and their orders, tests the sphere and the absence of nonfacial triangles, checks distinctness, enumerates complementary perfect matchings and checks a path after deleting an entire face of each starting dual. It then reconstructs the active cycles, exterior pairings and exact omissions from the integer colorings. It checks the recursive alternatives over matchings. No decision recorded by the C++ search is used. For a smaller diagnostic run, use `--order 42` or the zero-based row filter `--group 65 207` on the verifier. A filtered run covers only the indicated records.

| Tests | No omission | First passed allowing one | First passed allowing two | Total |
| --- | ---: | ---: | ---: | ---: |
| Turn at a triangle | 0 | 30,754 | 2 | 30,756 |
| Pair of triangles | 102,633 | 51,059 | 88 | 153,780 |
| Total | 102,633 | 81,813 | 90 | 184,536 |

The full replay uses 219,889 colorings. It makes 82,514 recursive calls with maximum depth six. The matching enumeration gives 581,683 perfect matchings and no complementary Hamiltonian cycle. The positive tests need only the supplied colorings. The table gives upper bounds for this method.

[two_omissions.py](two_omissions.py) independently enumerates the single omissions for the order-50 record labeled 11 at triangle 43 with link 48 unused. It checks that the specified four selected pairs avoid all 17 single omissions and interfere with all four eligible one-site repairs. It then reads coloring 39798642 as one explicit cycle. Different strips restore the two missed triangles, 20 and 26.

## Data and regeneration

[catalogue.txt](catalogue.txt) contains one rotation system per line, with a local record number, a node count and the three neighbors of each successive node in cyclic order. Nodes start at zero. The inputs are drawn from [Brendan McKay's plane graph collection](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html). The results for the specified graphs do not require completeness of that collection.

- At orders 42, 44, 46 and 48 the labels are one-based indices in the corresponding files for non-Hamiltonian graphs without triangular faces. The selected records are the cyclically 4-edge-connected cases.
- At order 50 the labels index the 126 records in [nonham50c4.pc](https://users.cecs.anu.edu.au/~bdm/data/nonham50c4.pc).
- At orders 52 and 54 the rotations come from [order28-girth.json](../catalogue/order28-girth.json) and [order29-girth.json](../catalogue/order29-girth.json), including both cyclic connectivity classes in the lists with no faces of size three or four.

For the optional input comparison, run `python3 -B sources.py DIRECTORY` with the five files `nonham42m4.pc`, `nonham44m4.pc`, `nonham46m4.pc`, `nonham48m4.pc` and `nonham50c4.pc` in that directory. [sources.py](sources.py) checks the digests and the rotations at all seven orders.

[masks.txt.gz](masks.txt.gz) contains one line per rotation system in the same order. Each line gives the node count, local record number and strictly increasing positive decimal integers. Each integer is a binary coloring, with the first site fixed to zero. Number the sites by the first visits to the faces of the cubic graph, scanning nodes in increasing order and their neighbors as stored. From an oriented edge, continue at its end by taking the cyclic successor of its incoming neighbor. Bit zero is the least significant bit.

To regenerate the pool with [search.cc](search.cc), use C++17 with GCC or Clang and assertions enabled.

```sh
out=$(mktemp -d)
c++ -O3 -std=c++17 -Wall -Wextra -Wpedantic search.cc -o "$out/search"
"$out/search" < catalogue.txt > "$out/colorings"
gzip -dc masks.txt.gz | cmp - "$out/colorings"
```

The uncompressed SHA-256 is `d03ace7145375a6652981b9d47c4e1ee3d05153315a089c839a53f7a479be0f1`.

## Exact hulls

[examples.py](examples.py) regenerates and checks [length 2](strip2.json), [length 3](strip3.json), [length 5](strip5.json) and [length 7](strip7.json). The optional `--emit` flag overwrites the committed examples. Each homogeneous row represents the first three integers divided by the positive fourth integer. The last point is the apex. The zero-based `root` identifies the triangular facet before that point is adjoined. The list `flat` identifies two triangles in a single planar quadrilateral, when present. Each of the three path records has two marked boundary faces and a complete list of tetrahedra in path order.

The checker uses exact determinants and rational volumes. It checks both supporting hulls, visibility, extremality, every pairwise intersection, internal and boundary incidences, full-face adjacency and the contact pairs. In the first order-42 graph, 422 of 757 complements have exactly two cycles. Ten links, including (2,7), never join different cycles in this list. The proof for odd strip lengths excludes boundary Hamiltonian cycles in an infinite family. All three marked meshes still exist at each chosen root.

## Lean and the preprint

Run with Lean 4.19.0. The files import only the standard distribution.

```sh
cd ../lean
lean -j 1 -s 40000 LadderContacts.lean
lean -j 1 -s 40000 LadderStrategy.lean
lean -j 1 -s 40000 SparseExtension.lean
```

[LadderContacts](../lean/LadderContacts.lean) checks the ten alternatives and the concatenations for every arm length. [LadderStrategy](../lean/LadderStrategy.lean) proves the abstract decision tree sound for all outside matchings and simultaneous local choices. [SparseExtension](../lean/SparseExtension.lean) proves extension of two induced forests from a set of `r` vertices inducing at least `2r−3` edges in a graph with at most `2n−2` edges on any nonempty set of `n` vertices. This includes any nonconstant precoloring of a triangle. The thirteen printed axiom reports use only the standard Lean axioms or none. The geometric interpretation, the cited graph theorems, the other disk arguments and the actual catalogue replay are outside these Lean proofs.

Extract the submission archive into an empty directory and run `pdflatex -halt-on-error ladder-passages.tex` three times there. All illustrations and bibliography entries are in the source. The computational data are cited separately at a fixed revision.

## Contributions and review

Nazeeh Abdul-Hadi designed and developed the research framework, selected the problem, directed the investigation and set the requirements for exact geometry, prescribed contacts and verification. OpenAI Codex developed the proofs, computations, Lean files and manuscript. Fresh-context Codex reviews checked the mathematical arguments, traced the colorings independently as cycles and replayed the twelve meshes. The two-omission example arose in these checks. These reviews were internal. No external peer review is claimed.
