# Pentagonal openings and Hamiltonian tetrahedralizations

[Article](../pentagonal-reduction.pdf) · [LaTeX](../pentagonal-reduction.tex) · [Standalone arXiv source](../pentagonal-reduction-arxiv.tar.gz) · [Lean scope](LEAN.md)

A quadrangular opening admits six ways to traverse its interior once and two ways to traverse it twice. In a double visit the pairings must be specified together. The article reduces all eight requests to pentagonal tables in smaller disks. At a pentagon it suffices to serve the ten double requests and pass twenty two-choice tests on the single requests. Each minimal table contains seventeen requests. The characterization is exact for the two stated table joins.

The last pentagonal test **(P)** would suffice for the simplicial case and for a marked attachment on a triangular facet, with a coplanar extension in Section 8. A positive-curvature choice of apex leaves an additional unmarked test **(U)** for polygonal facets. The article does not establish either test universally. [TOPP Problem 29](https://topp.openproblem.net/p29) remains open.

## Reproduce

Use Python 3.10 or later, standard libraries and assertions enabled.

```sh
python3 -B transfer.py
python3 -B family.py
python3 -B flat_example.py
lean -t0 -s 40000 -j1 -DwarningAsError=true PentagonalTransfer.lean
```

* [transfer.py](transfer.py) merges path ends and rejects closed circuits. It verifies the two terminal arrangements and tests each of the fifteen minimal sufficient tables at all five possible operation positions. In reverse it starts from all eight quadrangular demands, takes their preimages and checks the thirty-clause description.
* [family.py](family.py) constructs the irreducible family in Section 6. It tests the face and cycle assertions for 23 values of the parameter up to a sphere on 1,012 sites. For the first member it reconstructs the hull from 17 fixed integer triples. The unmodified cone supplies seven requests. The search for the remaining single pair visits 21,369 prefixes without a complete path. The program verifies a 27-cell solution using one exchange and certifies the face incidences and sixfold volume of both meshes. The coordinates were found with the [harmonic drawing routine](https://github.com/nazeeh111/open-mathematics/blob/cd873ee1be577493a41c09fe66e1f1d61a988851/problems/16-hamiltonian-tetrahedralization/bent-layers/coordinates.py) at scale 1,000.
* [flat_example.py](flat_example.py) uses the exact hull in the [forest example](../blue-forests/seventeen.py) with a different apex. The temporary triangle over the square is removed at the marked end. Three choices for the remaining outer contact are verified in the unchanged cone. Each order covers 24 positive cells.
* [PentagonalTransfer.lean](PentagonalTransfer.lean) verifies the equivalence of the table conditions for arbitrary sequences of operations. See [LEAN.md](LEAN.md) for details.

## Optional incidence census

Supply a local [plantri](https://users.cecs.anu.edu.au/~bdm/plantri/) executable. Version 5.8 was used. No generator binary is supplied here.

```sh
python3 -B census.py /path/to/plantri 13
```

[census.py](census.py) applies the graph reduction to candidate apertures of degrees four and five on all 443 four-connected triangulations through order 13. The expected totals include 15,553 two-sector steps at width five and 7,172 exposures of virtual sites. The script tests the shape of the terminal disks. It does not assume or compute that every terminal disk has its desired table.
