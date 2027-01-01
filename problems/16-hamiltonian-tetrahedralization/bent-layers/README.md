# Crossings between layers in Hamiltonian tetrahedralizations

[Paper](../bent-layers.pdf) · [LaTeX](../bent-layers.tex) · [Standalone arXiv source](../bent-layers-arxiv.tar.gz)

How often must a path return across the same layer of a vertex cone? The answer can grow with the size of the polytope, even when both ends and the cone vertex are free.

## The example in Theorem 1.1

Each arm in Figure 10 has two designated interfaces. A crossing uses one full triangular face of the tetrahedralization. The load of an interface counts how many of its faces the path crosses.

| Parameter | Sites | Cells in the displayed cone | Six loads in an optimal path |
| ---: | ---: | ---: | :--- |
| 2 | 862 | 1,715 | 5, 5, 5, 5, 4, 4 |
| 8 | 1,078 | 2,147 | 17, 17, 17, 17, 4, 4 |
| 30 | 1,870 | 3,731 | 61, 61, 61, 61, 4, 4 |

The proof covers every integer parameter at least two and every simplicial convex realization. The apex and path may be chosen together. The optimum maximum is twice the parameter plus one. One example with repeated blocks has 18 interfaces and different widths in each of its three stages.

The lower bounds concern vertex cones. Other tetrahedralizations may have different cells and interfaces. The general existence question in [TOPP 29](https://topp.openproblem.net/p29) remains open.

## Reproduce the checks

Use Python 3.10 or later with assertions enabled. The checks need only the standard library and read the source files here. Run in this directory.

```sh
python3 -B check.py
python3 -B three_arms.py
python3 -B coordinates.py
python3 -B check_text.py
```

* [check.py](check.py) builds the boundary triangles from the annulus lists and derives the dual from oriented edges. It verifies both walks in Figure 1 on the same 117-cell mesh. It also checks 175 prescribed passages, 348 paths with free ends and 1,050 cycles with specified openings at the two caps. A shortest-path calculation tests the lower bound after relaxing the restrictions on intermediate reflections.
* [three_arms.py](three_arms.py) assembles the sphere using the eleven disks of each cap. It checks the links, orientability, Euler characteristic, all triangles and the absence of chordless four-cycles. It constructs the full traversal for an apex in each of the three arms, tests every adjacency and counts all rim crossings. It runs on six spheres with one, three or four blocks in an arm.
* [coordinates.py](coordinates.py) generates and checks an 862-site integer realization. The supporting planes, strict signs, cells, volume identity, face incidences and the 1,714 consecutive steps are all tested on the integers. The construction adapts the project's [sparse drawing](https://github.com/nazeeh111/open-mathematics/blob/81338b279b3fc123d0bc83caee64ffdaa0515a5f/problems/16-hamiltonian-tetrahedralization/pentagons/family.py) and [lifting algorithm](https://github.com/nazeeh111/open-mathematics/blob/81338b279b3fc123d0bc83caee64ffdaa0515a5f/problems/16-hamiltonian-tetrahedralization/hard-instance/generate.py). The accepted integers define one example. No existing realization is rounded in the theorem.
* [check_text.py](check_text.py) compares the paper's triples, path strings, cap diagram, disk choices and long traces with the verifier. It also compares the triangle labels and two paths used by Lean to the graph input. Run this check from the repository or with the standalone source placed next to the verification directory.

The optional command [`python3 -B extended.py`](extended.py) tests 8,405 cases of the cost formula with five ordered pairs of rim lengths and every pair of gaps from one to 41. It compares each cost with a shortest-path calculation and verifies an attaining path on the corresponding sphere with one final alternating annulus. It also constructs three-arm examples with one, five and eight successive blocks per arm. The largest has 3,013 sites, 6,017 cells and 48 measured interfaces.

To write the verified integer example to a new file, run

```sh
python3 -B coordinates.py --json > example.json
```

The JSON uses zero-based indices. The apex is site 657. Each entry of `order` is a tetrahedron with four vertex indices. A `rims` entry gives an edge and its label, consisting of the arm and the position of the preceding annulus. A step crosses that rim if the common face minus the apex is its edge. The SHA-256 of the JSON including the final newline is

```text
32491ed00eb557f283dd3a45842e0957217053046a1a213ca1115c6bca41b54f
```

## Lean verification

Use Lean 4.19.0. The files import only `Std`.

```sh
lean -j1 -s 40000 -t0 -DwarningAsError=true BentLayers.lean
lean -j1 -s 40000 -t0 -DwarningAsError=true Puncture.lean
```

[BentLayers.lean](BentLayers.lean) first treats a chain with an initial forward crossing and any number of returns. It proves the displacement bounds by induction and handles all integer translates of the second interval. It proves the load formula in this abstract model and its balanced specialization.

The second inductive model records the decomposition of the auxiliary graph into chains and cycles. Its inputs distinguish two ends in the same row, ends in opposite rows, and no ends. A chain between rows carries its two lifted positions, a step certificate, and a starting position distinct from those of earlier chains between rows. The theorem `direct` shows that a chain crossing just once must start at position minus one. Counting the components in `count_components` gives the two parity identities and an upper bound on the number of ends in terms of the wide load. The theorem `block` proves both the odd and even bounds, including the minimum of four in the even case. The theorem `six` gives the largest and total load inequalities for two odd and one even arm once the component records and external parities are supplied. The axiom reports are subsets of `propext`, `Classical.choice` and `Quot.sound`.

[Puncture.lean](Puncture.lean) checks the listed two paths after deleting the star of local vertex 3. The kernel computes endpoint incidence, consecutive adjacency and exact coverage of the numbered faces. The theorem `Puncture.test` depends on no axioms.

The formal proof starts with a decomposition of the auxiliary graph supplied by the caller. The extraction of the components from a traversal, the connectivity of the surfaces, the assembly of the paths and the geometry of the tetrahedra are in the paper. These files do not formalize the whole article or a resolution of TOPP 29.

## Disk provenance

The disk is adapted from Brendan D. McKay's [catalogue of plane graphs](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html), distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Take the spherical dual of record 792, counting from one, of [nonham44m4.pc](https://users.cecs.anu.edu.au/~bdm/data/nonham44m4.pc). Number faces from zero and remove triangles 15, 24 and 33. The data for the intact disk and its ordinary routings are in the earlier [pentagonal disk certificate](https://github.com/nazeeh111/open-mathematics/blob/81338b279b3fc123d0bc83caee64ffdaa0515a5f/problems/16-hamiltonian-tetrahedralization/pentagons/patch.json). The new routing deletes the star of the private site numbered 3. The paper includes all required lists.

With an existing local copy of the catalogue file one can additionally reconstruct the original 44 triples by passing its path as the sole argument to `check_text.py`. This optional provenance check verifies the SHA-256 of the file first.

Nazeeh Abdul-Hadi directed the mathematical investigation. OpenAI Codex developed the arguments, computations, Lean proofs and manuscript. The article gives the contribution statement.
