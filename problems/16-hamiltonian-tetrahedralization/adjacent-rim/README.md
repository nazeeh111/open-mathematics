# Adjacent end faces in a cone on a disk with two interior vertices

Run `python3 -B check.py` with Python 3.10 or later. No packages, input files,
network access, random seeds or numerical tolerances are needed. Keep
assertions enabled.

The [article](../adjacent-rim.pdf) treats vertex-only, face-to-face fillings
that keep the boundary triangles of a prescribed region. Its rim is chordless.
The two interior vertices have only true polytope edges incident with them
in the original disk. Polygonal facets and exact alignments are allowed.

The guarantee for a single prescribed pair of adjacent rim ports holds
through seven sides, or nine in general position. For convex projections
it holds at every size. A failure on a subdisk can coexist with all three
outer end pairs in the original cone on the surrounding polytope.

## What the checker covers

* It rebuilds the boundary before each coning in the three small cases and
  checks all 15 orders, including each possible extra ear.
* It verifies a convex projection with two hexagonal facets. The two
  chains of odd length five give an 18-cell passage. The checks use exact
  determinant signs, signed boundary cancellation and face adjacencies.
* For each of the two obstruction examples it verifies the lift, strict
  supporting triangles, upper facet, flat quadruples, unique triangulations,
  roots, side tests and segment exclusions.
* It checks the two initial residual pairs of the expansion argument
  and finds all three exterior passages in each of the four starting
  disks with 21, 23, 25 or 27 triangles.
* Independently of the proof using a private polygon, it enumerates all
  admissible fillings for both fixed examples by signed faces and affine
  circuits. It searches each dual from one prescribed end to the other
  and repeats the search at every other consecutive pair.

| Rim | First cell count | Fillings in consecutive sizes | Total | Serving the pair at v |
| --- | ---: | --- | ---: | ---: |
| 8 | 10 | 1, 4, 5, 5, 4, 2 | 21 | 0 |
| 10 | 12 | 1, 4, 6, 8, 11, 9, 6, 3, 1 | 49 | 0 |

The general geometric arguments, the proofs for arbitrary rim size,
and the completeness of the signed search are mathematical proofs in
the paper. The article leaves TOPP 29 open.

## Formal scope

Run the following command with Lean 4.19.0 and its standard library.

```sh
lean -t0 -j1 -DwarningAsError=true AdjacentLadders.lean
```

[AdjacentLadders.lean](AdjacentLadders.lean) proves the ordered Hamiltonian
path through the two odd ladders and their joining cells, with arbitrary
odd lengths. The first length is `r = 2*m + 1`, the second `s - 2 = 2*n + 1`.
The theorem `two_odd_ladders` proves exact coverage and no repeated node,
requires the two prescribed ends, and checks each consecutive link in
an explicitly defined graph. Its axiom report contains only `propext`,
`Classical.choice` and `Quot.sound`. The geometric realization of graph
edges by shared triangular faces, signs and the census remain outside
the formal theorem.

## Building the article

The [source](../adjacent-rim.tex) is a single amsart LaTeX file.
The figures are written in TikZ, and references are embedded.
Run `pdflatex -no-shell-escape -halt-on-error adjacent-rim.tex`
three times in a fresh directory with the source alone.
