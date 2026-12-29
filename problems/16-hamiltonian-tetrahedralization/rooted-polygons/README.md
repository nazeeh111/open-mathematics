# Blocked triangles and prescribed traversals

Companion code for [the paper](../blocked-triangles.pdf) and its [standalone TeX source](../blocked-triangles.tex). Use Python 3.10 or newer with assertions enabled. The programs use only the standard library. No downloads or generated data files are needed.

Run the three checks from this directory.

~~~sh
python3 -B check-paper.py
python3 -B check-rows.py
python3 -B check-exchanges.py
~~~

The first command also runs the following two examples. These commands are useful for checking their results separately.

~~~sh
python3 -B icosahedron.py
python3 -B spanning.py
~~~

## What is checked

- [icosahedron.py](icosahedron.py) tests every candidate supporting triple for the small hulls before and after stacking. It checks the parity example, all 27 octahedral parameter choices and the three end pairs for the cube and for the ray examples with one through eight interior sites. A side is free exactly when its endpoints lie strictly on opposite sides of the line through the two tips.
- [spanning.py](spanning.py) contains the full 24-site input, insertion order, trees and cycle lists. Its matching enumeration finds 939 perfect matchings. Their complements have two through six cycles with multiplicities 674, 56, 203, 2 and 4. At the specified perturbation of 1/4096, the 21 free sides are exactly the complementary diagonals. One exchange gives the same 44-cell mesh for all three pairs of contacts. A separate 46-cell traversal repairs three omissions, including an adjacent pair. The checks cover supports, projection, every cell intersection, boundary, volumes, order and contacts.
- [check-paper.py](check-paper.py) compares the numerical tables, trees, orders and examples with the TeX source. The direct path counts are 16 for each of the three listed endpoint pairs using a single contact and zero for each pair of contacts. A witness is reconstructed for each positive count. It verifies the nonspanning example in Figure 1 and checks the general construction on the tetrahedron, Figure 1 and all 22 nonempty prefixes of the large example.
- [check-rows.py](check-rows.py) tests the two-tree theorem independently of the geometry. It enumerates disjoint induced trees satisfying the local hypotheses and every eligible opening on eight small labelled spheres. All 5,022 cases admit a cycle with the stated properties. In 58 cases a nonfacial triangle outside the two trees separates them. This is a finite check of the proof.
- [check-exchanges.py](check-exchanges.py) enumerates matchings after each possible single omission and sums the two host counts for every free edge. It checks all 63 entries against direct path counts on each of the 21 geometrically verified meshes. It also compares every single-omission count with an enumeration of connected two-colorings. Exactly 16 of the exchanges permit all three turns. Three permit two turns each, and two permit none.

## Source of the graph

The 44-vertex record comes from [Brendan D. McKay, Plane graphs](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html), Australian National University. We use record 548, counting from one, of the list of non-Hamiltonian cubic polyhedral graphs without triangular faces in file `nonham44m4.pc`. McKay [distributes the data](https://users.cecs.anu.edu.au/~bdm/data/) under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).

We took the plane dual and relabelled both the sites and triangles starting at zero. The coordinates, rooted polygon, exchanges and traversal orders are supplied here. The complete printed data are enough to replay every test.

## Constructing a realization

[realize.py](realize.py) takes triangles on consecutive integer site labels starting at zero. Pass a sequence of face indices starting at the opening. Each later face must attach along one boundary edge and introduce a new site. The function rejects a noninduced branch.

~~~python
from realize import realize

faces = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
result = realize(faces, [0, 1])
print(result.vertices, result.apex)
~~~

The three opening labels in increasing order go to the unit coordinate triangle. The returned object also holds the limiting planar positions, heights, two perturbation parameters and final projected positions. It uses exact rational arithmetic. The general construction chooses conservative parameters by the determinant bound in the paper, so its output can have much larger numerators and denominators than the explicit coordinates in the example.

The construction creates new coordinates for an abstract input. A traversal on an existing polytope must use its given coordinates. Failure of the original cone at the specified contacts does not exclude other meshes or an unconstrained path.
