# Joining contours by color changes

This directory accompanies [Joining contours by color changes in Hamiltonian tetrahedralizations](../contour-switches.pdf). Use Python 3.10 or later with assertions enabled. All computations use the standard library. Run the following from this directory.

~~~sh
python3 -B replay.py
~~~

This command regenerates both saved meshes in memory, compares the complete JSON data and checks the geometry. It makes no network requests and leaves the files unchanged. It also constructs both five-piece versions using the general integer bound.

## What the examples establish

| Input | Vertices | Quadrilateral facets | Initial cells | Minimum paths after at most one round | Cells in the two-round path |
| --- | ---: | ---: | ---: | ---: | ---: |
| [n107.json](n107.json) | 107 | 0 | 196 | 2 | 212 |
| [n107-flat.json](n107-flat.json) | 107 | 3 | 196 | 2 | 212 |

The two initial paths each visit 98 cells. The two rounds use eight strict forward flips apiece. The lower bound for one round fixes vertex 0 as the apex and allows free ends and reverse flips. The separate obstruction to a traversal in an unmodified pull applies to every apex. The paper proves these bounds for the family and leaves the general existence question open.

Each file gives Cartesian integer vertices and uses zero-based labels. The field `disk` lists the triangles opposite the apex. The field `facets` triangulates the boundary, so a quadrilateral contributes two triangles. The two end contacts are in `marks`. Each entry of `rounds` lists the shared triangular faces on which that round operates. The field `order` lists the final tetrahedra. The maps in `blocks` convert local site labels to global vertex labels. Local site 10 is called *a* in the paper.

## Reconstruct a traversal from the coloring

[The solver](switches.py) takes a valid pull and its initial coloring. Points may use three Cartesian coordinates or four finite homogeneous coordinates throughout. Entries must be integers or exact rational numbers. The solver divides each homogeneous row by its own nonzero last coordinate before testing signs and volumes. Negative representatives are allowed. Mixed row formats and points at infinity are rejected.

The example below starts with the saved disk and colors. The optional `allowed` argument to `solve` restricts the available sites. The value `pair_color=1` permits three-flip replacements on the blue side. The ordinary selection fails on this disk. Allowing the shared-base repairs gives 16 flips and reproduces the full order.

~~~sh
python3 -B - <<'PY'
import json
from pathlib import Path
from switches import Disk

z = json.loads(Path("n107-flat.json").read_text())
d = Disk(z["vertices"], z["apex"], z["disk"])
c = {v: int(v in z["color1"]) for v in d.N}
assert d.solve(c) is None
cost, sites, groups, _ = d.solve(c, details=True, pair_color=1)
joint = [g.sites for g in groups if g.cost == 3]
result = d.build(c, sites, joint=joint)
assert cost == 16 and list(map(list, result["order"])) == z["order"]
print(cost, "flips,", len(result["order"]), "cells")
PY
~~~

The implementation enumerates groups for small instances. The polynomial-time result in the paper uses weighted linear matroid parity. The solver does not search over initial colorings or optimize three-flip replacements on both sides at once.

## Independent finite checks

* [seed.py](seed.py) gives the 21 rows of the triangular insertion and an exact finite chart. [replay.py](replay.py) enumerates all lower triples, checks the projected area, reconstructs the two Tutte fragments and their contracted pentagonal prism, and excludes a Hamiltonian cycle in a separate search visiting 30,287 prefixes. It checks all 1,225 strict support inequalities in the combined disk.
* [local.py](local.py) builds the small open and closed examples. Together with the two 12-vertex inputs in [small.json](small.json), these give 79 admissible initial colorings up to reversal. Direct host enumeration and group selection agree on all 360 choices of coloring and allowed candidates. They also agree when joint repairs are allowed on either specified color, a further 720 tests. The replay also checks a cancellation, a boundary diagonal change and a joint repair. In a separate rational disk, opposite hosts share their outer tip. The replay confirms that a strict central flip alone does not authorize a three-flip replacement. The field `source` in the small examples is an index in the original sample.
* [rounds.py](rounds.py) compares the one-round formula for every path budget with 65 actual rounds on three integer polytopes. The graph test covers all 49 connected simple graphs of maximum degree at most three through six nodes, all 4,799 edge markings on those representatives and 2,511 round and port assignments. It includes abstract reverse moves. Run `python3 -B rounds.py` for this comparison alone.
* [terminal.py](terminal.py) expands the two initial path certificates. [chains.py](chains.py) checks the two parallel rounds and compares the concatenated order with the order reconstructed from the selected changes on the saved examples. The replay verifies supporting planes, volumes, all face incidences, both end contacts and all 22,366 pairwise intersections of output cells on each saved mesh. It also checks the circuit count on all 1,069 chord matchings with two through ten ends.

## Generate another integer example

~~~sh
python3 -B chains.py 5 1
~~~

The arguments are the number of pieces and a flag. Use 1 for the version with straight rim turns and 0 for the simplicial version. Five pieces with flag 1 give 133 vertices, four quadrilateral facets and a path of 265 cells. An optional third argument writes the JSON to a new file and refuses to overwrite an existing one.

The constructor first builds the rational lifting and then rounds along each ray with the scale proved in the paper. The two saved four-piece inputs use a smaller scale of 10 to the power 26, preserving the rim rays exactly and rounding the other Cartesian coordinates. The replay regenerates those inputs with `make(4, flat, compact=True)` and rechecks the required signs and coplanarities. With `--write-fixtures`, the replay can recreate missing saved inputs without replacing existing ones.

## Provenance

The capped cubic graph is the first record of `nonham38m4.pc` in [Brendan McKay's *Plane graphs*](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html), from the list of 38-vertex cubic polyhedral graphs with no triangular faces. McKay [distributes the data](https://users.cecs.anu.edu.au/~bdm/data/) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The disk removes one dual face and relabels the sites. Its coordinates come from a rescaled projective chart of the [84-vertex integer realization](https://github.com/nazeeh111/open-mathematics/tree/d46e0be2b6a857344a9c468e43836eace595e3e0/problems/16-hamiltonian-tetrahedralization/hard-instance), rounded and rechecked. All inputs required for the replay are included here.
