# Forced loss of blocked walls in Hamiltonian tetrahedralizations

[Read the paper](../blocked-walls.pdf). The complete input and exact replay are in [check.py](check.py). Use Python 3.10 or later with assertions enabled. No external packages, network access, or local data files are needed.

Run both checks from this directory. The second reads the TeX source one level up. The geometry replay also works on its own.

~~~sh
python3 -B check.py
python3 -B check-paper.py
~~~

The default runs all finite checks and constructs the full examples for 2, 3 and 6 copies. To select different counts, pass integers at least two.

~~~sh
python3 -B check.py 2 4
~~~

## What is checked

* The 44-node cubic graph has 939 perfect matchings. Deleting node 17 leaves 163 choices for a spanning graph of degree two. In both cases every such graph is disconnected.
* The second script compares the 44 triples, insertion order, complementary path and three route tables to the manuscript. It independently rules out the required Hamiltonian cycles by counting paths with their two ends fixed after removing the opening.
* The initial drawing, all 223 triangles of a copy, the parent pairs, containment signs, blocked and free edges, two required crossings and all local routes are checked over integers. The six-copy case includes the modified layer and every slot of the ordinary layers.
* In each complete example the program constructs the equilibrium lifting, checks strict supports at all other vertices and verifies that all charged wall sets and their regions are disjoint across copies.
* It performs both exchanges at each internal copy with exact signs of the affine dependence. It checks the complete boundary and internal face incidences, counts lost blocked walls, then checks the actual orders in the same repaired mesh for all three pairs. It also verifies a free traversal and the shorter paths in the untouched cone mesh with their exact sets of omissions.
* The program lifts the 115-vertex standalone example, including the 223-cell free and 225-cell three-turn witnesses. For each assembled example it recovers the two-colorings from the three optimal dual cycles. It checks both color classes are connected, identifies all monochromatic triangles, and computes the cycle rank of the monochromatic subgraph on blocked edges.
* For two, three and six copies the solids have 241, 355 and 697 vertices. The marked meshes have 479, 709 and 1,399 cells. The free meshes have 475, 705 and 1,395 cells.

The code verifies the finite sign, graph, and path calculations. The proof for arbitrary meshes, the induction through additional layers, and the optional perturbation to general position are in the paper. This family admits Hamiltonian tetrahedralizations. It obstructs retaining all initially blocked walls.

## Data

The core triples are the plane dual of Brendan D. McKay's [Plane graphs](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html), file nonham44m4.pc, record 548 counting from one. The graph was dualized and relabelled from zero as in the companion paper *Blocked triangles in projections of convex three-polytopes and prescribed paths through tetrahedra*. The original [data](https://users.cecs.anu.edu.au/~bdm/data/) are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The opening, polygon and disk assignments used here are given explicitly in the paper and implemented in the program. The unscaled nine-triangle disk comes from the last example in *Saturated projections and Hamiltonian tetrahedralizations of convex three-polytopes*.
