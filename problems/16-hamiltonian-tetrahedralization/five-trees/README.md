# Five tree deletions and prescribed paths in a pentagonal disk

[Article](../five-trees.pdf) · [LaTeX](../five-trees.tex) · [arXiv source archive](../five-trees-arxiv.tar.gz)

The graph theorem gives five decompositions of a pentagonal disk into fans. Each remaining graph has a collapsible weak dual. Its twenty routings use the faces of that graph as indivisible regions with all local pairings allowed. Example 5.3 explains why a fan of actual tetrahedra may lack one of these pairings.

The cone theorem applies when the original polygonal facets form a sparse pentagonal disk satisfying the two rim conditions. Here all local pairings can be realized by triangulating those facets. The theorem does not assert this for every convex polytope.

## Reproduce the examples

Run in this directory with Python 3.10 or later, with assertions enabled. Both scripts use only the standard library.

```sh
python3 -B check.py
python3 -B tube.py
```

[The labeling check](check.py) replays the jumps in the icosahedral example and the exceptional triangle in the paper. The three digits for each triangle give its clockwise side jumps. A vertex jump on an inner edge defaults to zero at the rim and one elsewhere. The exceptional data specify the other values. The code checks the jumps, integrates them to obtain corner labels, finds the designated sides and owners, and tests the five orders using actual earlier neighbors. In the first example the retained graph has 19 edges. In the second the jumps around the triangle on vertices 6, 7 and 10 are 3, 1 and 1.

A separate part of the same program constructs weights by matching unit slots. It requires only the angular conditions used in the proof and drops conditions on what the rim sends. The 25 inputs are the icosahedral disk, its 20 single-edge mergers, the three-merger example, and three pentagonal tubes. Two choices of tie breaking and five thresholds give 250 order checks. The two runs may use coincident orientations.

[The geometric check](tube.py) constructs the smallest tube in Example 5.2 from twelve integer triples. Supporting determinants recover its fourteen facets and their edges. Six quadrangles give 64 triangulations at the specified apex. Each tetrahedralization has fifteen positive-volume cells. Six times their total volume is 1832. The script follows selected sides through actual face adjacencies and checks all path endpoints and coverage. Across the 64 meshes it finds all twenty requests. The possible counts for a single mesh are 10, 14, 15, 16, 17, 18 and 19. The coloring argument in the example proves completeness of this enumeration for that apex.

## Lean 4 scope

[FiveTrees.lean](FiveTrees.lean) uses the standard library. It was checked with Lean 4.19.0.

```sh
lean -t0 -j1 -s 40000 -DwarningAsError=true FiveTrees.lean
```

* `owner_table` verifies the ten clockwise label triples with owner first. `crossing_at_owner`, `double_crossing` and `opposite_owner` verify the local tests in the directed-cycle argument.
* `slot_excess` checks the exceptional count in the triangle construction. `edge_budget` verifies the total, and `sum_le` and `each_budget` prove that equality in the sum of a finite list of weak inequalities forces equality at each entry.
* `no_terminal_graph` checks the contradiction among the two sparsity bounds, the degree sum and the rim restriction. `opposite_sectors` checks the impossibility of a passage between opposite sectors under the stated local degree and parity conditions.

The ten axiom reports use only propositional extensionality, classical choice and quotient soundness. The finite decisions use kernel reduction. The module contains no proof omissions or additional axioms. The plane embeddings, existence of the angular orientation, global fan construction, contraction and lifting procedures, and geometric conclusions are proved in the article. They are outside the formal verification.
