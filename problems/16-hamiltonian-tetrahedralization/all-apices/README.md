# Blocked walls at every apex

The [article](../all-apices.pdf) and [standalone source](../all-apices.tex) prove exact costs for reaching a path partition from the best pull. Each example itself has a vertex-only Hamiltonian tetrahedralization. These examples obstruct methods that keep every initially blocked wall.

## Run the checks

Use Python 3.10 or newer with the standard library and assertions enabled. From this directory run

```sh
python3 -B check.py
python3 -B family.py 2 --flat --geometry
python3 -B family.py 3 --geometry
```

The first command checks the central disk and its three surrounding layers. It uses the triangle labels in Table 1 to classify complements of matchings, checks every orientation sign in the lifting, and verifies the site chosen as apex by computing the five minors of its exchange. It checks the remote exchanges, physical incidences, lost walls, visits and preserved end contacts for all three kinds of passage.

The second command builds the example on 626 vertices with nine trapezoidal facets. The third constructs the example on 877 vertices in general position. For both, the program checks the cyclic lists of the belts and every choice of the breaks and internal apex cap. The cyclic test additionally places the apex in each slot in turn and checks that the final and initial cells of each order meet across a face. It expands the local paths, performs the changes in two rounds where needed and checks the final boundary, incidences, counts and path partitions. The geometric flag checks each support and every test on an old side or a protected side as seen from each remote vertex. It uses the leading integer coefficients from the paper. For the trapezoids the two component triangles are required to have their fourth vertex in the same plane.

The generator checks the construction using the indicated host diagonals. The proof for all initial choices of quadrilateral diagonals is in the paper. The code does not enumerate target tetrahedralizations. The lower bounds use the geometric and graph arguments, including the local nonexistence of a Hamiltonian cycle on the original graph with and without label 17.

## Construct a mesh

For a positive integer parameter `h`, run `python3 -B family.py h`, replacing `h` by its value. The order is 251 times the parameter plus 124. Use small values for testing as the validation visits all subsets of the possible breaks. For example, to write a complete one-path example to a new file, run

```sh
python3 -B family.py 2 --flat --export example.txt
```

An export starts with the pulling vertex and numbers all vertices from zero. A `vertex` record gives the index and four hexadecimal integers X, Y, Z, D, interpreted as (X/D, Y/D, Z/D). A `facet` record is a triple of vertex indices in the chosen triangulation of the boundary. A `flip` record gives the round, the three vertices of a wall and the two tips. Each `cell` record lists a tetrahedron by its four vertex indices. The cell records appear in traversal order. Omit `--flat` for the version with no four vertices coplanar. The high-order perturbation in this version is part of the construction. No perturbation is applied to a user input.

## Data and scope

[template.py](template.py) adapts the previous [fixed-apex checker](https://github.com/nazeeh111/open-mathematics/blob/f7f51d695e16b83265fdf505f4d5413c1ea5454a/problems/16-hamiltonian-tetrahedralization/blocked-walls/check.py). Table 1 of the new paper uses the relabeled plane dual of [Brendan D. McKay's plane graphs](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html), one-based record 548 of `nonham44m4.pc`. The [data](https://users.cecs.anu.edu.au/~bdm/data/) are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). No download is needed. The new [local checks](check.py) and [global generator](family.py) are independent of the rest of the checkout. The computations use exact arithmetic. No Lean verification of this article is claimed.
