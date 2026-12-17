# Paths through triangulated disks with small boundary

[Preprint](../rim-paths.pdf) · [LaTeX](../rim-paths.tex) · [Self-contained source archive](../rim-paths-arxiv.tar.gz)

Let $D$ be a triangulated disk with $r$ boundary edges. Suppose every vertex is at distance at most two from the boundary in the edge graph and each vertex at distance two has even degree in the full disk. There is a Hamiltonian path in the triangle adjacency graph with the following boundary contacts.

| $r$ | Contacts that can be prescribed | Failure of a stronger statement |
| --- | --- | --- |
| 3 | Any two distinct edges | This already prescribes both ends. |
| 4 | Any one edge | Some pairs are impossible. |
| 5 | Neither edge needs to be specified | A specified edge can be impossible. |
| 6 | No general guarantee | A disk can have no spanning path at all. |

The earlier three-edge case with all interior sites adjacent to the boundary follows from [Puig i Surroca, Theorem 5.5](https://www.ub.edu/comb/koljaknauer/Gil_manuscript.pdf#page=54). The preprint gives the reduction and credits that result.

For a convex three-polytope choose a vertex $p$ and let $B$ be all **other** vertices on facets through $p$. Let $K_p$ consist of the remaining vertices sharing no facet with any member of $B$. If $|B|\le 5$ and $K_p$ is independent in the true edge graph, a vertex-only tetrahedralization with a Hamiltonian dual path exists. We use the [edge-star theorem](../star-routing.pdf) at selected odd-degree sites. The boundary fans at $p$ still offer $5-|B|$ prescribed contacts. The disk theorem can also apply directly when $K_p$ has edges. Section 6 gives examples with a quadrilateral facet and arbitrarily many cycles inside the disk. All tetrahedra in these examples use the original coordinates.

In [the marked seam example](../gluing/seam.md) a pair of unmarked traversals fails to splice even after a flip. Corollary 5.2 replaces one host cell by a traversal whose two contacts are prescribed at its lateral faces. It works across a triangular section with true sides, subject to the stated conditions on the child. The argument does not supply a decomposition of every polytope.

## Replaying the proof

Run the commands from `problems/16-hamiltonian-tetrahedralization` in a POSIX shell. Use Python 3.10 or later, gzip and a C++17 compiler with unsigned 128-bit integers, such as GCC or Clang. Keep assertions enabled.

```sh
set -e
export PYTHONDONTWRITEBYTECODE=1
out=$(mktemp -d)
python3 dominated/words.py
python3 dominated/sharp.py
python3 dominated/family.py
c++ -std=c++17 -O3 dominated/products.cc -o "$out/products"
gzip -dc dominated/records.txt.gz > "$out/rows.txt"
python3 dominated/replay.py "$out/rows.txt" "$out/products"
```

[words.py](words.py) checks the leaf and trivalent cases of the induction, all 130 ordered binary comparisons, the final matches and the directional choice. Its letter `B` as a **type** denotes $F$ of Table 2, with both a through marker and an end. As a **state**, `b` denotes the one-end state $B$ of Table 1. The uppercase letters in `LUR` indicate an omitted connection. Lowercase `lurab` name the five states with one end.

[sharp.py](sharp.py) constructs the three point sets over the rationals, determines all supporting planes and checks the literal contents of [sharp.json](sharp.json). It determines adjacency by intersections of three labels and computes the possible ends by a subset recurrence. The rows of Table 4 give respectively `02 03 13`, `23 24 25 34 35 45` and the empty list. The last case was also checked starting at every cell. For these same polytopes the file records paths on 12, 18 and 18 tetrahedra in the pulls at vertex 0. In particular, none is a counterexample to TOPP 29.

[family.py](family.py) checks the rational support inequalities and the three explicit path orders from Proposition 6.2 for $m=4,6,10$. The hulls have 12, 14 and 18 vertices and one quadrilateral facet each. It accepts other even sizes at least four. The argument for all sizes is in the preprint.

### The finite certificate

The 53,851 [records](records.txt.gz) are lower bounds for sets of attainable path matchings. The decompressed text has SHA-256 `8fd07cd4ffae4f5fa588e68880c20bf451d6c43010efb06556eab06c4c53e51b`. The checker needs no trust in their generator. [replay.py](replay.py) traces strings of paired labels and computes the images of individual matchings. It checks the initial strips, both operations with one operand and both closing tests. It also constructs all legal products of keys and the two tables for joining individual matchings. [products.cc](products.cc) performs the resulting subset tests for all ordered pairs of retained records. Projection of products onto states present in the certificate is safe because the checker looks for containment of an entire retained set. Dropping other states cannot create a positive inclusion.

To regenerate all records and check the comparisons by a different method, continue in the same shell.

```sh
c++ -std=c++17 -O3 dominated/forest.cc -o "$out/forest"
"$out/forest" --records > "$out/generated.txt"
cmp "$out/rows.txt" "$out/generated.txt"
```

[forest.cc](forest.cc) uses connected components and vertex degrees at each joint. Running it without arguments checks the construction without printing the records. The search keeps minimal sets under inclusion, then checks every legal operation again on the resulting table. Per-key dominance uses subsets of matching sets. The proof applies to strips of unbounded size by induction.

| Comparison | Rooted | Five marked branches |
| --- | ---: | ---: |
| Initial records | 32 | 5 |
| Finished records | 519 | 1,405 |
| Open records | 7,617 | 44,310 |
| Ordered concatenations | 34,982 | 475,689 |
| Joins at a new root | 5,135,138 | 205,505,205 |
| Leaves appended | 519 | 1,405 |
| Trees completed | 3,347 | 19,394 |
| Closing tests | 232 | 42 |

Each line gives the computation (0 rooted, 1 central), the type index, the form index, the number of columns truncated at two, and the promised matchings. Rooted type indices follow $P,W,E,F,X,Y,Z$ starting at zero. Central indices count marked branches. Forms 1, 2, 3 mean finished strips of length one, positive even length and odd length at least three. Form 4 is a bare leaf. Form $5+2a+b$ has distance parities $a,b$ in Section 4.2. Read each word two letters at a time as disjoint unordered pairs, with `d` for the open root and `e,f` for endpoints. These words describe individual matchings, whereas the words of Table 2 describe sets of alternatives.

## Lean 4

From the problem directory, with Lean 4.19.0 on the path, run the following commands. The second module uses kernel reduction on the complete search in each example. It can take significantly longer to check than the first.

```sh
cd lean
out=$(mktemp -d)
lean -j 1 -s 40000 -o "$out/RimTree.olean" RimTree.lean
lean -j 1 -s 40000 -o "$out/RimSharp.olean" RimSharp.lean
```

* [RimTree.lean](../lean/RimTree.lean) proves that the stated promises persist under all allowed binary joins and checks the two closing rules for the ordered binary tree model. The path table is defined explicitly.
* [RimSharp.lean](../lean/RimSharp.lean) defines a spanning path using a permutation of the entire triangle index list. The theorem `correct` proves the enumeration equivalent to existence of such a walk. The graph constructor counts common labels in the given triangles. The owner triangles come first in the order of the listed markers, so row indices for five sides stand for gaps 0, 2, 3, 4, 5. Theorems `pairs4` and `pairs5` compute the exact lists. Theorem `impossible6` excludes every pair of endpoints in the specified six-marker graph.

Neither module uses `sorry`, native decision procedures or problem-specific axioms. The interpretation of the word operations as path splices, the expansion into plane trees, the certificate for arbitrary expanded nodes, and the spatial geometry are outside these Lean proofs. The finite matching certificate has the two separate executable checks above.

## Attribution

Nazeeh Abdul-Hadi selected TOPP 29, required the original geometry and the all-mesh standard for a negative answer, and directed the investigation toward the missing endpoint conditions at a seam. He requested literature checks, independent auditing, formalization and publication-ready sources. OpenAI Codex developed the arguments, examples, implementations, Lean proofs and manuscript in this investigation. Fresh-context Codex reviewers tested the proofs and examples. This is an internal audit of an author preprint. No external peer review or arXiv submission is claimed.
