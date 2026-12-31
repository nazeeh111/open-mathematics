# Joining two four-cell stars in Hamiltonian tetrahedralizations

[Article](../paired-seams.pdf) · [LaTeX](../paired-seams.tex) · [arXiv source](../paired-seams-arxiv.tar.gz)

Two exterior paths must be kept. Each path specifies two faces on the boundary of a region of eight tetrahedra. A successful filling connects the two exterior paths twice, forming one Hamiltonian cycle.

In Figure 1 of the article the seam is the triangle `pab`. The four contacts are `pbc`, `pda`, `pbq` and `psa`. Every letter names a vertex, and the order of letters in a simplex is immaterial. Theorem 2.1 assumes the chords `ac` and `aq` meet the closed triangles `pxb` and `prb`, respectively, and that `xr` crosses the interior of the seam. Three ordinary forward flips suffice and fewer ordinary flips in either direction cannot work. The two local chord crossings may lie on the axes or on base edges.

If `xr` is instead a diagonal of a boundary facet, Theorem 3.1 applies when both chords avoid the base edges and at most one meets its axis. For two aligned stars Theorem 4.1 gives an exact criterion. The signs of two plane crossings decide whether a join exists. The construction can switch diagonals inside a true boundary facet. Appendix A gives the sharper criterion for keeping all original exterior triangles. An eleven-vertex example has no join with every triangle fixed. Either one of two boundary diagonals may be switched to permit a join.

With just one opposing cell, Theorem 5.3 assumes `ac` crosses the interior of `pxb`, `qx` crosses the interior of `pab`, and `pda` is an internal triangle. Then a join exists exactly when `qx` misses `ac` or `qd` crosses the interior of `pac`. A further theorem determines whether a successful join needs two, three or four ordinary flips. The negative examples below preserve specified contacts. They leave unrestricted TOPP 29 open.

## Run the checks

Run the following commands from this directory with Python 3.10 or later and Lean 4.19.0. The Python programs use only the standard library and need assertions enabled. Both Lean files import only `Std`.

```sh
python3 -B check.py
python3 -B independent.py
python3 -B coretest.py
python3 -B positive.py
python3 -B opposing_cost.py
python3 -B fixed.py
python3 -B fixed_branches.py
lean --trust=0 -j1 -s 40000 -DwarningAsError=true PairedSeams.lean
lean --trust=0 -j1 -s 40000 -DwarningAsError=true SeamLower.lean
```

### Integer geometry

[`check.py`](check.py) works with four-entry homogeneous coordinate rows in a common affine chart. All chart values are strictly positive. The signs of the integer determinants are the orientation signs. The program finds supporting planes, checks extremality, matches the shells, follows each replacement and checks every step of the completed cycles. For the strict seam it exercises all nine combinations of the two spoke positions. It also tests all three sign cases of the double alignment and the extra boundary switch on a pentagonal facet. For the single opposing cell it exercises both strict exits, the tied exit and the displayed orders. The distance checks are in [`opposing_cost.py`](opposing_cost.py).

For an exclusion the program creates all nondegenerate four-subsets of the local vertices. It requests a cell with a specified signed boundary triangle, updates the outstanding triangle requests, and branches over every option. Every admissible filling occurs among the completed positive chains by Lemma 5.1. An extra chain would only make the exclusion harder. There is no assumption of flip connectivity. The final search tests both pairings and permits a one-cell path.

| Region | Choices of cell count and number of completed lists | Total | Successful joins |
|---|---|---:|---:|
| One star and one opposing cell | 5 cells × 2, 6 × 3, 7 × 2 | 7 | 0 |
| Two aligned stars with diagonal `ab` | 8 cells × 4, 9 × 3, 10 × 4 | 11 | 0 |
| Two aligned stars with diagonal `xr` | 8 cells × 1, 9 × 4, 10 × 6 | 11 | 0 |

Both examples have explicit unrestricted Hamiltonian paths, also checked by the program. The larger example has fifteen vertices, minimum degree four and a single quadrilateral facet. Its initial disk with diagonal `ab` has just two triangles with three inner vertices. Each has a unique corner of degree four.

### Reducing to smaller regions

When both double-alignment inequalities fail, two visits are forced. Removing them leaves seven vertices. The determinant signs have three possibilities and the three quadrilaterals have eight choices of diagonals. The checker examines all 24 combinations in Table 1, with 22, 25 and 25 completed chains respectively. All 72 fail. For the single-star criterion the two six-vertex boundaries contribute five and two lists, again with no successful pairing.

### Independent replay

* [`independent.py`](independent.py) searches for compatible sets of tetrahedra with the exact required volume. It works with the full exterior and recovers the 7, 11 and 11 fillings without using the signed-boundary recurrence. It checks both pairings by a separate subset search.
* [`coretest.py`](coretest.py) uses that second method for the seven-vertex region with all boundary triangulations allowed. It reproduces Table 1.
* [`positive.py`](positive.py) checks legality on the full hull for an independent set of examples. It also constructs the 19-vertex example of two joins sharing one piece. The starting mesh has 29 cells. Six flips produce one 35-cell cycle.
* [`opposing_cost.py`](opposing_cost.py) enumerates formal move sequences on the seven labels allowed in the one-cell problem. Then it tests both two-flip orders and examples with exact minima of three and four flips using actual coordinates.

### Keeping all exterior triangles

The fixed-boundary test in Appendix A depends on three simultaneous equalities in addition to the signs in Theorem 4.1. The equalities can force a failure even when changing the boundary would give a join.

* [`fixed.py`](fixed.py) expands all 126 four-row determinants in the exceptional case. There are 12 identically zero, 112 with fixed signs and two with both positive and negative coefficients. Nine sign combinations suffice for the remaining boundary searches. Each has 4, 8 and 13 completed lists in the three tests. None of the 225 lists admits the two paths.
* [`fixed_branches.py`](fixed_branches.py) checks each of the additional successful orders against full hulls, including the original boundary triangles and both exterior paths.

The eleven-vertex example in Appendix A has two quadrilateral facets. The signed boundary calculation and the compatibility search recover the same fillings. The following counts record each filling once, even if it allows several joins.

| Diagonals | Fillings | With a join |
|---|---:|---:|
| Original `ab` and `xc` | 12 | 0 |
| `xr` and `xc` | 26 | 7 |
| `ab` and `bd` | 27 | 3 |
| `xr` and `bd` | 23 | 9 |

### Lean scope

[`PairedSeams.lean`](PairedSeams.lean) represents a tetrahedron by a canonical subset of nine distinct labels. It checks that each listed replacement has the required old cells, that the new cells are unused, and that all intermediate lists consist of distinct four-element cells. In the final list it checks that the two paths partition the cells, each consecutive pair shares exactly three labels, and each marked face has a unique owner at the specified end.

The file proves `strict_seam`, `flat_seam`, `both_aligned`, `zero_case`, `negative_case`, `opposing_cell`, `strict_exits`, `two_moves`, `third_move`, `fixed_pair` and `fixed_singleton`. Including both values of each Boolean parameter, the eleven declarations cover seventeen combinatorial constructions. Each of these declarations reduces in the kernel with no axioms.

[`SeamLower.lean`](SeamLower.lean) checks the finite lower-bound search of Theorem 5.5. It represents subsets by seven-bit masks, enumerates changes on five labels, and searches for both pairings of disjoint paths. Without either two-flip shortcut, its restricted formal search reaches no join in at most two moves. With the two added crossing restrictions it reaches none in at most three moves. The file includes positive controls for each of the three costs. `unjoined_two`, `unjoined_three` and `controls` report only `propext`. `no_shortcut` and `double_tie` additionally report `Quot.sound`.

The geometric justification of the move restrictions, the correspondence of geometric meshes to the finite representations, the general gluing argument and the negative filling results remain outside Lean.

## Rebuild the paper

The archive contains one self-contained source with inline TikZ figures and bibliography. From a fresh directory containing the extracted source, run this command three times.

```sh
pdflatex -halt-on-error -interaction=nonstopmode paired-seams.tex
```

Nazeeh Abdul-Hadi developed the research framework, chose the problem, directed the investigation and set the requirements for exact geometry, verification and publication. OpenAI Codex developed the arguments, examples, programs, formal checks, figures and manuscript.
