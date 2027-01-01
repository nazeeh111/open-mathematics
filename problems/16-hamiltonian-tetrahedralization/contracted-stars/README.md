# Contracting vertex stars in Hamiltonian tetrahedralizations

[Paper](../contracted-stars.pdf) · [LaTeX](../contracted-stars.tex) · [Standalone arXiv source](../contracted-stars-arxiv.tar.gz) · [Lean scope](LEAN.md)

**Can we plan a walk that only visits each large region once?** Theorem 1.1 chooses the outside path before filling any of the regions. It applies when the plane dual after grouping is essentially four-connected, each large region can join any two distinct ports, and ordinary triangles that could be missed have an ordinary neighbor across a free side. Theorem 1.2 tests this connectivity condition for independent stars on a five-connected triangulation by looking only at cycles of lengths five and six. Theorem 3.2 gives the four-connected version.

Two examples show where the conditions matter.

* On a polytope with 211 vertices and a quadrilateral facet, three strict flips make **one mesh work for all ten contact pairs** through a chosen vertex. Every pull there fails for every prescribed pair. Losing six cells is optimal for a common mesh under the stated interfaces. This minimum does not apply when the interfaces may change.
* For every positive integer `k` there is a rational example on `147k + 32` sites before stacking. Every independent contraction satisfies the connectivity test. Of `76k` designated strictly blocked triangles, any set of independent stars misses at least `2k`, and some choice misses just that many. The original pull still works for all three turns at the opening. The example rules out a proposed selection of stars.

The general [Open Problems Project question](https://topp.openproblem.net/p29) remains open.

## Reproduce the checks

Use Python 3.10 or later, standard library only, with assertions enabled. Run the commands from this directory in a copy of the repository. The two spatial programs accept an optional `--write FILE` to export the coordinates and all orders. The ordinary commands leave no generated files.

```sh
python3 -B criterion.py
python3 -B ports.py
python3 -B audit.py
python3 -B solid.py ../pentagons/patch.json
python3 -B check.py
python3 -B coordinates.py
lean -t0 -s 40000 -j1 -DwarningAsError=true ContractedStars.lean
```

* [criterion.py](criterion.py) compares the short-cycle criteria against actual vertex deletions. It runs over all 69 independent sets of an icosahedron, and all independent sets within the middle cycle of each of three related spheres. These are tests of the general proof.
* [ports.py](ports.py) lists the ten rows of Table 1. For both diagonals and all 45 choices of two changed disks, it allows **all** pairings at a changed disk, including crossings. The maximum numbers of permitted contact pairs are seven and eight.
* [audit.py](audit.py) checks the printed tables against the computed data. It also gets the lower bound a second way, using the colors of the twenty original sites. It compares the available contact pairs separately for all 90 choices.
* [solid.py](solid.py) uses [lift.py](lift.py) and the previously published [pentagon data](../pentagons/patch.json). It constructs the 211 integer sites and verifies all 417 true facets, the three strict crossings, face incidences, positive volumes, the total volume and all ten traversals on the same 416 cells. The exported order lists are indices into the list of cells, starting at zero.
* [family.py](family.py) generates the two disks and the repeating band. [check.py](check.py) tests links, Euler characteristics, the seam distance of eleven, the short-cycle counts with a certificate on a single side, both three-color permutations, the independent selection and the six binary words. Its optional choice of two sites in the initial disk also meets the interior branch triangles before the first rung.
* [coordinates.py](coordinates.py) produces the first rational example with a stack, 180 sites in all. Integers `[x,y,z,w]` represent the point `(x/w,y/w,z/w)` with positive denominator. The order lists use the nonzero face indices as labels, with the stack as coning vertex. Each of the three orders has 353 cells.

The two JSON exports are deterministic. Their SHA-256 digests are

```text
d0604bacd74546eda0fe7367fd7a658b824809e0fbd6ef62247d28c139ea73c7  solid.py
249e79704afa694ee41b1c1e6ea149de3ccaf7a86f4e5e537db4bc4c07bf0f0b  coordinates.py
```

## Provenance and contributions

The 41-triangle disk and its passage certificates come from [Pulling and Hamiltonian tetrahedralizations of five-connected convex three-polytopes](../five-connected.pdf). The underlying graph is adapted from record 792 of Brendan D. McKay's [plane graph catalogue](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html), distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [data notes](../pentagons/README.md#the-disk) specify the dualization, deletions and relabelling. The input [patch.json](../pentagons/patch.json) has SHA-256 `da2df777b7f791d22bf227e7044bf6594d7b1570e240d8558eb51b777fd8bd19`. The realization of the blocked strips uses [the rooted polygon theorem](../blocked-triangles.pdf).

Nazeeh Abdul-Hadi selected the problem, developed the research framework, directed the investigation and specified the exact geometry, prescribed contacts, verification and publication requirements. OpenAI Codex developed the arguments, constructions, programs, formal proofs, figures and manuscript. Independent project checks included vertex cuts, prescribed turns, the two-disk bounds, both spatial examples and the printed orders. This is an unrefereed preprint.
