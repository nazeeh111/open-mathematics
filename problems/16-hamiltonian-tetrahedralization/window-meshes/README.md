# Windows and pinches in Hamiltonian tetrahedralizations

[Paper](../window-meshes.pdf) · [LaTeX](../window-meshes.tex) · [arXiv source](../window-meshes-arxiv.tar.gz)

If every cell in one tetrahedralization of a convex three-polytope has at most two interior edges, there is a vertex-only Hamiltonian tetrahedralization with at most $2n-7$ cells. A cycle in the supplied dual suffices for a Hamiltonian cycle in the new mesh. Interior edges may be adjacent. Their two circles then share a pair of cells, called a window. Opposite interior edges give a single shared cell, called a pinch.

The paper proves an insertion theorem for this class and a prescribed passage between the strict exposed faces of a terminal sector. It treats all polygonal facets without moving the vertices. A polytope of minimum degree five has no mesh of this kind. The unrestricted question in [TOPP 29](https://topp.openproblem.net/p29) remains open.

## Exact examples

Use Python 3.10 or later with assertions enabled. From this directory run

```sh
python3 -B checks.py
```

The script uses the standard library, the [separate mesh auditor](../cactus-meshes/audit.py) and the elementary operations and fixtures in the [cactus directory](../cactus-meshes/). For an isolated staging copy pass that directory as the first argument, for example `python3 -B checks.py ../cactus-meshes`.

The script verifies the printed seven-vertex passage, all eight examples in the table, 18 additional marked pairs, 96 nested returns, and three junctions in which a strict crossing is followed by a switch on a polygonal support. Geometric checks cover 60 supplied meshes and their intermediate or final fillings. There are 310 audited meshes counting repetitions of intermediate pieces and 26,184 checks of pairs of cells. Both 22-site branching meshes have four pinches and four windows. An endpoint count rules out a traversal on the old cells, and the changed meshes each have a 28-cell Hamiltonian cycle. The tests exercise the constructions on these families. They are independent of the general proof and do not implement a solver for all inputs.

## Lean boundary paths

With Lean 4.19.0 run

```sh
lean --trust=0 -j1 -s 40000 -DwarningAsError=true WindowPaths.lean
```

[WindowPaths.lean](WindowPaths.lean) defines graphs from terminal sectors, windows, row exchanges, pinches and concatenation. Its `valid` condition excludes an exceptional complementary chain at a pinch, since its two end labels are the poles of the parent and hence span an interior edge. The reason this condition holds on an actual mesh is proved in the paper. The file proves that row covers exist in all valid expressions and end covers in nonexceptional ones. A walk is a list of vertices with successive pairs related by a graph edge. The two lists together permute the whole list of sites and have no repeated vertex. For an exceptional chain the file gives a spanning walk between each choice of ports on opposite rows. All four axiom reports use only `propext` and `Quot.sound`.

The geometry, realization of this recursive graph by the boundary patches, volume identities, cell counts and global assembly have written proofs. They are outside the scope of the Lean file. See also the preceding [cactus theorem](../cactus-meshes.pdf) and its [cell-count file](../cactus-meshes/CactusMesh.lean).
