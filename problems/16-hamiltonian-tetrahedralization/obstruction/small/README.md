# Polyhedral graph census for small orders

The computation tests a sufficient condition depending only on the embedded edge graph of the polytope. It allows polygonal facets, arbitrary real coordinates and coplanar vertices in non-supporting planes. The graph generator enumerates spherical embeddings up to isomorphism and reflection. By Steinitz's theorem and uniqueness of the spherical embedding of a 3-connected planar graph, these are exactly the combinatorial types of convex 3-polytopes. Every conclusion for a graph applies to every convex realization of that graph. [Plantri generator and manual](https://users.cecs.anu.edu.au/~bdm/plantri/) · [Brinkmann and McKay, *Fast generation of planar graphs*](https://users.cecs.anu.edu.au/~bdm/papers/plantri-full.pdf)

## Two sufficient certificates

For each possible apex, discard all facets through it. A path through every remaining polygon exactly once, crossing a common edge at each step, suffices. Triangulate each polygon as a path entering and leaving through the specified sides. Cone the resulting triangles from the apex. This tiles the polytope by nondegenerate tetrahedra because each base lies in a facet avoiding the apex. The proof covers arbitrary facet sizes. [Facet path argument](../../facet-path.md)

Some records admit no such ordering for any apex. In those cases triangulate each polygonal facet avoiding the apex as a fan, and search directly for a path through its triangles, crossing a common edge at each step. The output path can revisit an original facet through different triangles. Fan roots for a pass are chosen at a common cyclic offset in the stored boundary cycles. The code tries all apex vertices and several offsets as needed. A successful path is sufficient. Failure of both tests would leave a type unresolved.

The program reads the cyclic rotations from plantri, traverses directed edges to recover the faces, and checks the Euler characteristic. A depth-first search returns a path. A separate membership check validates coverage, distinctness and consecutive shared edges on the face vertex sets or triangle triples before counting the record. Two distinct facets of a convex 3-polytope having two common vertices necessarily share the segment between them as an edge. Counts are checked against the table of convex polytopes in the pinned plantri manual. An incomplete run or an uncertified record causes failure. The generator's completeness is an external dependency.

**Outcome.** Every convex 3-polytope with at most 16 vertices admits a vertex tetrahedralization with a Hamiltonian dual path. This is a computer-assisted bounded result.

The ordinary census checks every combinatorial type on 4–11 vertices directly. The second census checks only minimum-degree-four types (none exist on four or five vertices). To obtain an unrestricted bound through the last completed order of the second census, delete and restore vertices of degree three using the geometric reduction. This inductive inference does not imply that the resulting tetrahedralizations share an apex. [Degree-three restoration](../../construction.md)

## Reproduction

Requirements are Python 3, Bash, a C compiler and a C++17 compiler supporting the standard GCC/Clang population-count and trailing-zero builtins. Run in this directory. The source archive is verified by SHA-256 before compilation. The two pipelines stream all graphs and retain only counts. Temporary build files are under the ignored directory `.work/`.

```sh
mkdir -p .work
curl -fsSL https://users.cecs.anu.edu.au/~bdm/plantri/plantri58.tar.gz -o .work/plantri58.tar.gz
bash run.sh > .work/results.txt
diff -u counts.txt .work/results.txt
python3 verify_example.py
```

The plantri switches are `-p` for simple plane graphs, `-c3` for connectivity at least three, `-m3` or `-m4` for the minimum degree, and `-a` for ASCII rotation systems. No edge, face-size or symmetry filters are applied. `counts.txt` has columns for vertex count, requested minimum degree, certified graph count, number simplicial, number nonsimplicial, and number requiring the second test. Counts in the two runs overlap. Large collections of input rotations or paths can be regenerated from the pinned source.

## Order 16

At order 16 the 16 disjoint plantri residue classes together contained **31,199,068** minimum-degree-four records, the count in the plantri 5.8 manual. Of these, 65,619 were simplicial and 31,133,449 were nonsimplicial. The whole-facet test succeeded on 31,187,561 records. The fan-triangle test supplied the other 11,507 paths. Degree-three restoration covers all remaining order-16 hulls by the previous order bound. The restored path may use several apices.

After building the same pinned plantri binary and checker as above, run:

~~~sh
python3 order16.py .work/plantri .work/check
~~~

The driver checks every residue's exit status and record accounting, followed by the published aggregate count. The final output is `verified 31199068 65619 31133449 11507`. The decoder and path checker operate on true facet rotations, with no coordinate-based general-position test. This enumeration remains outside Lean.

There is also an edge-count consequence without a separate census. Deleting a degree-three vertex loses its three incident edges and can add only missing pairs among its three neighbors. Thus the edge count cannot increase. A convex polytope with at most 33 edges therefore reduces to a tetrahedron or a core of at most 16 vertices, since minimum degree four would require at least twice as many edges as vertices. Restoring the deleted vertices gives a Hamiltonian mesh for every convex 3-polytope with at most 33 edges.

Nazeeh Abdul-Hadi specified the unrestricted vertex-only question and all-mesh counterexample criterion. OpenAI Codex extended the census and checked the certificates. Completeness relies on the plantri enumeration.

## Example where crossing a facet twice matters

The ordinary census finds a whole-facet path on every type through 11 vertices. At 12 the cuboctahedron shows this sufficient condition can fail. Every edge separates a triangle from a square, so the facet graph is bipartite with eight triangles and six squares. Every vertex lies on two triangles and two squares. Thus for every apex the patch has bipartition sizes six and four. A path alternating between the classes cannot cover the patch. This establishes the smallest order of failure for the whole-facet condition, conditional on the complete enumeration through 11.

The cuboctahedron in `example.json` is record 868 in the 5.8 enumeration with `-pc3m4a 12`. Its vertices are the midpoints of the edges of the cube with corners at triples of signs. The file gives integer coordinates, cyclic neighbor lists, an apex and 14 base triangles in path order. The Python checker computes the supporting planes from the coordinates, matches the resulting polygons and their edges to facial walks obtained with the opposite traversal convention, verifies each polygonal triangulation by ear removal and tests consecutive triangle intersections. An independent subset search checks the bipartition conclusion at every apex.
