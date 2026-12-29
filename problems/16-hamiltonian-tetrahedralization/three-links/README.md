# Checks for three exceptional links

The [paper](../three-links.pdf) gives two uses of an incidence assignment. A cycle in the graph of opposite sides may be useful for a spanning path if it separates two marked points. In the construction of a spanning cycle we instead seek a tree after splitting the boundary site. The [LaTeX source](../three-links.tex) includes the proofs and all figures.

## Reproduction

Use Python 3.10 or later with its standard library. Run from this directory.

```sh
python3 -B pairs.py
python3 -B deletions.py
python3 -B geometry.py
python3 -B rotations.py
```

The programs check explicit finite examples. The assignment search uses backtracking and is intended for the supplied sizes. The unbounded results, reductions at separating triangles and nonvanishing of the signed sums have written proofs.

## Incidence pairs

[pairs.py](pairs.py) uses [sphere.py](sphere.py) to recover and check the embedded sphere, the triangular faces, the absence of separating triangles and the three exceptional links of each input. The program searches for two incident choices per black triangle by filling the required degrees at the sites. It tries the orientations of the resulting cycles and the specified orientation on the terminal path when there is one.

For each choice of an exceptional link and either end of its primal side, the program checks each opposite-side cycle by deleting its dual crossings with the digons present. The two other digons must be separated. The program then solves the incoming-link requirement directly and checks the selected primal tree and the complementary path. In the supported cases it checks both the split tree and its complementary dual tree, the side assignments, the single spanning cycle and the use of each specified link.

The columns of Table 1 count dual nodes, colored examples, paths, cycles using one site for the cuts and cycles using adjacent sites. There are 385 examples, 2,310 paths and 87 cycles. The last output line gives the distribution of the number of opposite-side cycles over the chosen path witnesses. Multiple witnesses can exist.

In [spheres.txt](spheres.txt), one line gives the node count, the comma-separated rotations and the decimal mask of black nodes. Node zero is encoded by the letter a and uses the least significant bit. The rotations come from [plantri](https://users.cecs.anu.edu.au/~bdm/plantri/) with arguments `-c4ad n` for sphere size n from 9 through 15. For sizes 9 through 13 keep every choice of n−1 black triangles with no white-white link and three disjoint black-black links. For sizes 14 and 15 keep the cases with all three black-black links on one face. The two additional size-14 examples have cuts at adjacent sites. The input file fixes the sample without requiring a particular version of the generator.

## Deleting an adjacent pair and preserving a mark

[deletions.py](deletions.py) exercises the individual edge criterion in Theorem 1.3. It subdivides the three exceptional links of each cofacial sample, joins their new nodes to one hub and adds the prisms on a square, hexagon and octagon. All twelve labeled inputs have bipartite cubic polyhedral graphs with no nontrivial three-edge cut. A direct traversal search checks all 450 adjacent-pair deletions. It independently tests every pair in a graph made by joining two cubes at a deleted node, including the three pairs whose deletion must fail. The program enumerates the three-edge cuts in that last graph.

For each of the 900 choices of ordered adjacent nodes on the first twelve inputs, the program deletes the first node, suppresses its three neighbors and checks the two required links and the omitted link in a compressed cycle. There are 558 cases where the link to omit meets another exception, 210 with disjoint exceptions and 132 where the other two alone meet. In the latter two groups it independently finds a cycle with the split incidence construction and restores the two subdivision nodes. The disk search is used after the reductions in the paper.

Another test places a cube fragment at a designated path end or next to a cycle omission. There are 1,155 path insertions and 87 cycle insertions. To test the second diagonal of the four-site rim it subdivides a black triangle at an exceptional side into three triangles as in the paper. On all 64 resulting requests it checks the split construction, the two retained links and the omitted link. These generated inputs may have separating triangles. The stricter checks in [sphere.py](sphere.py) remain the default for the original sample.

## Integer solids

[geometry.py](geometry.py) constructs the high-degree examples from three odd gap lengths and takes one adjacent-site example from the sample. It sets a triangular face to the unit coordinate triangle, solves the barycentric equations on the remaining sites, and integrates the unit folds. It clears denominators and divides by the common factor. Every candidate triangle must support the resulting hull strictly. The tests use integer or rational arithmetic.

For each of 19 cycles the program chooses an eligible leaf and checks the corresponding pull. It separately constructs a stacked point at each of the two incident facets, giving 38 marked meshes. The tests include the stacking inequalities, strict support of the new faces, positive volumes, the signed tips at shared faces, the boundary, the volume sum and every step and requested contact. Face-to-face conformity of the cones also follows from the ray argument in the paper. The program prints the gap lengths, site count, largest absolute coordinate bit length, and pairs consisting of the pulling site and cell count.

## Rotations at either end

[rotations.py](rotations.py) reconstructs the 84-node example from the chord list, four cross links and cyclic orders. It checks the 28 rotations in one copy, then independently enumerates the full component by rotations at either end, identifying a path with its reverse. It finds 784 paths and 3,136 directed steps. It also checks that a different spanning path starts with the pentagon on nodes 25, 24, 11, 10 and 9. Deleting that interval gives a pull with 79 cells on an integer realization. This example has 30 odd faces and concerns the conversion of arbitrary input paths.

The two copies use a modified fragment of Brendan D. McKay's [Plane graphs](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html), record 792 counting from one in [nonham44m4.pc](https://users.cecs.anu.edu.au/~bdm/data/nonham44m4.pc). The [original data](https://users.cecs.anu.edu.au/~bdm/data/) are licensed under [Creative Commons Attribution 4.0](https://creativecommons.org/licenses/by/4.0/). Using the numbering of the [companion catalogue](../ladders/catalogue.txt), the construction removes nodes 23 and 32, relabels the rest in path order, reflects the second copy and adds the four peer links shown in the paper.
