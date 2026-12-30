# Vertex insertion and the cost of preserving a Hamiltonian tetrahedralization

[Preprint](../branching-edges.pdf) · [LaTeX](../branching-edges.tex) · [Source package](../branching-edges-arxiv.tar.gz)

Suppose the vertices of a smaller three-dimensional hull are already present. What can survive in a traversal after we add the other vertices? Write $m$ for the number of connected components that the added vertices induce in the graph of true edges of the final polytope. The two tests below apply to any fixed input, including polygonal facets.

* With a mesh on the smaller hull, count $b$ cells lost from it and $s$ runs outside it in the final walk. Then $m\le 2b+s$, with one extra unit allowed if every cell is lost. The bounds are sharp.
* With only a final traversal, count the runs $s_0$ of cells using an added vertex. If $c$ of these cells enter the interior of the smaller hull in positive volume, then $m\le c+s_0$.

At a visit owning two adjacent triangular facets, [Table 1 and Figure 4](../branching-edges.pdf#page=7) specify thirteen insertions by their visible faces. The replacement in [Proposition 3.1](../branching-edges.pdf#page=6) uses 24 cells, keeps both contacts and creates eight more places to apply the operation. On a family of four-connected polytopes of maximum degree at most 32, the best worst-prefix cost has order $\log n$ in either test. This holds over all orders and meshes. On the same family there is an order with a cyclic traversal at every prefix from six vertices on, changing at most two previous cells at a step.

The proof extends the [stacked construction](../prefix-loss.pdf) to hulls without separating triangles. Neither theorem settles [TOPP Problem 29](https://topp.openproblem.net/p29). A placing order whose final path is free to enter and leave prefixes many times is outside the negative result.

## Replay

Use Python 3.10 or later with assertions enabled and Lean 4.19.0 with its standard library. The tests read no network data and write no output files.

~~~sh
python3 -B sharp.py
python3 -B audit.py
python3 -B mesh.py --deep
lean --trust=0 -j1 -s 40000 -DwarningAsError=true BranchingEdges.lean
~~~

The full depth-two check uses exact integers and can take several minutes. For just the smaller cases run `python3 -B mesh.py` or `python3 -B audit.py`. The audit already checks the two smaller constructions.

[sharp.py](sharp.py) constructs the fan examples for zero to four lost cells and one to four runs with a surviving cell, and for one to four lost cells when all are lost. It checks the visibility, flips, exterior faces, independence of the added vertices, complete orders and both cost parameters.

[coordinates.py](coordinates.py) supplies the dyadic inputs. The octahedron starts at $+e_1,+e_2,-e_1,-e_2,+e_3,-e_3$ in this order. Labels are allocated by depth, then by parent and slot order. For an input quadruple $a,b,c,d$ the assigned sites in order are `ijklABCDpIJKL`. The children are taken at $I,J,K,L$ in turn, at each split using the first then second sector corner. The displacement after clearing denominators uses the zero-based label. The square pyramid has no such displacement. The actual insertion order within each patch is `pijAlBCkDIJKL` with depth-first recursion.

[paths.py](paths.py) contains the local orders. [mesh.py](mesh.py) checks the signed supporting planes as the hull grows. The face sets must be the ones in Table 1 of the paper. For each elementary move the two sets of cells must agree with the two sign classes of the affine dependence on the five sites. The program checks the separating planes at the corners, the recursive exterior cells, both contacts, the intermediate orders, the completed boundary and the absence of nonfacial triangles on the octahedral examples. The two maxima begin at the starting host and include the intermediate steps of every patch.

| Host | Depth | Sites | Guards | Final cells | Max. lost from a prefix | Max. runs outside a prefix |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Square pyramid | 1 | 18 | 4 | 25 | 4 | 4 |
| Octahedron | 1 | 58 | 16 | 96 | 7 | 5 |
| Octahedron | 2 | 474 | 144 | 832 | 14 | 9 |

[audit.py](audit.py) rechecks the two smaller outputs from their coordinates and cells. For each of the 4,560 and 300 pairs it finds a strict separator if the cells are disjoint. For intersecting cells it combines weak separating planes until their joint equality forces precisely the common face. It also checks the exterior supports and equality of cell and hull volume, and compares the 13 local input tables with the lists in Lean.

[BranchingEdges.lean](BranchingEdges.lean) checks legal site indices, distinct cells, adjacency of consecutive cells, both ordered contacts and the loss bound at every step of the local list. The finite check `passages` has no axiom dependencies. The three arithmetic deductions from incidence and cut inequalities report only propositional extensionality and quotient soundness. The file has no placeholders or added axioms. Geometric validity, the recurrences giving the meshes, the graph inequalities and the tree cut are written arguments.
