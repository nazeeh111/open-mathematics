# Paired ends and a moving rim in Hamiltonian tetrahedralizations

Read the [paper](https://github.com/nazeeh111/open-mathematics/blob/main/problems/16-hamiltonian-tetrahedralization/axial-ends.pdf) or its [standalone LaTeX source](https://github.com/nazeeh111/open-mathematics/blob/main/problems/16-hamiltonian-tetrahedralization/axial-ends.tex). The [companion paper](https://github.com/nazeeh111/open-mathematics/blob/main/problems/16-hamiltonian-tetrahedralization/paired-fans.pdf) treats linear fans whose two end triangles are unpaired or on distinct paths.

Run both checks from this directory with Python 3.10 or later. They use the standard library and require assertions enabled.

```sh
python3 -B tied.py
python3 -B geometry.py
```

## Matched end triangles

`tied.py` takes the two end triangles to be paired together. Call `construct_tied(m, matching)` with a positive sector count and a list of disjoint pairs of lateral labels. Label `2*i` denotes the triangle at pole A on side i. Label `2*i+1` belongs to pole B. Indices begin at zero. Unlisted labels are unused. A returned integer is an exterior path index, with `len(matching)` reserved for the end-to-end path. A frozen set lists the vertices of a tetrahedron, with poles −1 and −2 and rim indices 0 through m.

For the six-sector example in Figure 1 the input is `construct_tied(6, [(0, 2), (4, 6), (8, 10)])`. An order and its reversal describe the same traversal.

The verifier reads the returned order, tests every contact and shared triangle, checks the bound of 2m − 1 cells, and recognizes the filling by removing paired ears between consecutive surviving axial sectors. The program runs every partial matching for m from 1 through 6. The respective counts are 2, 10, 76, 764, 9,496 and 140,152. It also checks the residual lists from Lemma 2.2 through nine sectors and 120 reproducible longer examples. The construction shares graph and ear operations with the companion paper. This copy runs independently.

## Exact coordinates

`geometry.py` uses integer determinants. It checks strict hull supports, sixfold volumes, conformity by signed affine circuits, shared faces and the displayed orders. It verifies the two-sector example with three returning intervals and the four-site motion including the support table. For each parameter below it examines all 511 nonempty subsets of the nine possible central cells omitting the pole edge. It searches for a Hamiltonian path on the entire dual of each valid filling, retaining all eight exterior cells.

| Parameter | Central sixfold volume | Total sixfold volume | Valid fillings | Traversable fillings |
| --- | ---: | ---: | ---: | ---: |
| −1 | 13,822 | 16,576 | 3 | 0 |
| 0 | 13,772 | 16,337 | 2 | 0 |
| 1 | 13,722 | 16,098 | 3 | 1 |

The affine determinant tests certify the signs throughout the motion. Rational examples of the lift and single flip for 4, 6, 8, 10 and 12 rim sites give traversal lengths 13, 21, 29, 37 and 45. The unrestricted existence question in TOPP 29 is open. Both constructions in this paper specify an exterior complex. The finite tests supplement the proofs.
