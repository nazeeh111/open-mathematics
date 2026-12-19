# Recovering a mesh from its tetrahedra of dual degree four

[Preprint](../reconstruction.pdf) · [LaTeX](../reconstruction.tex) · [Single-source arXiv archive](../reconstruction-arxiv.tar.gz)

Fix a triangulation of the facets using the given vertices. A cell has dual degree four exactly when none of its triangles is on that boundary. On a five-connected boundary triangulation the **nonempty set of all such cells determines the entire mesh**. With the empty set the only completions are pulls inducing the chosen boundary. This result applies to each choice of diagonals on polygonal facets. Nonempty prescriptions need not be realizable.

The proof solves the oriented boundary equations over the reals and proves integrality for the indicated prescriptions. It also gives a direct integer algorithm by integrating edge differences on the sphere. The four-connected variant needs minimum degree at least five. Its cost includes a factor of at most five for each independent integer entry used in the listing procedure in Section 5.

[TOPP 29](https://topp.openproblem.net/p29) still requires a way to select cells giving a Hamiltonian path or a counterexample excluding every mesh. The theorem shows that bounding the number of degree-four dual nodes by any constant cannot suffice, even when the hull is simplicial and five-connected.

## Reproduce

Use Python 3.10 or later with assertions enabled and a C++17 compiler. From this directory run

```sh
python3 -B check.py --large
d=$(mktemp -d)
python3 -B check.py --coordinates > "$d/points"
c++ -O3 -std=c++17 -Wall -Wextra -pedantic enumerate.cpp -o "$d/enumerate"
"$d/enumerate" < "$d/points"
```

[complete.py](complete.py) uses exact integer arithmetic. Pass integer triples and the triangles of a fixed boundary to `Surface`. Labels run from zero. The caller supplies a triangulated convex hull. The constructor checks supporting planes, vertex extremality, incidence, links and the short-cycle hypotheses. On a five-connected boundary `complete(cells)` takes the full nonempty interior set. It returns the unique mesh or `None`. The method `pulls()` yields pairs consisting of a vertex and its admissible pull. For the four-connected theorem set `allow_squares=True` and iterate `completions(cells)`, which also accepts an empty list. The implementation of this more general method integrates at **all** vertices.

### Checks on fixed coordinates

[check.py](check.py) carries out the following tests. [crosscheck.py](crosscheck.py) uses a second method based on outstanding triangles. In all tests a path step must share three labels. A mesh accepted by the oriented boundary test has disjoint interiors and meets face to face by Lemma 2.1.

| Input | Check |
| --- | --- |
| Twenty vertices with a separating quadrilateral | Direct branching and the four-connected reconstruction list the same 24 meshes with empty interior set. Twenty are pulls. They also agree on the two 30-cell completions of the single cell `(0,1,2,6)`. |
| [Twelve integer vertices](../transversals/search/verify.py) | The single-cell criterion gives 60 meshes, each with a path. |
| Two 32-vertex realizations | The same 49-cell path works with a simplicial boundary and with eight quadrilaterals. The sums of absolute volume determinants are 48,896 and 10,024 respectively. |
| Cuboctahedron with specified square diagonals | The triangulated graph is five-connected. Every formal pull has a flat term, so no pull induces those diagonals. |
| Fourteen-vertex antiprism with caps | An interior cell has a corner incident with no interior edge. The proof of the vertex count discards isolated vertices in the interior-edge graph. |
| [1,601 vertices](../pentagons/k26.json) | The 154 interior cells on 309 sites, together with the boundary, recover exactly the 3,270 cells of the stored Hamiltonian cycle. The order is checked separately. |

[enumerate.cpp](enumerate.cpp) is an independent enumeration for the twelve-point input supplied by `--coordinates`. It uses oriented faces and separating axes. All 538,344 meshes are accounted for. There are 12 pulls and 538,332 distinct nonempty sets. The distribution is Table 1 of the paper. The [earlier count](../descent/check_scope.py) instead uses minimal affine dependences.

### Lean scope

[BoundaryCompletion.lean](../lean/geometry/BoundaryCompletion.lean) formalizes the real coefficient argument for overlapping lists of incidences. A list follows the exclusive arcs of a link circle, and its consecutive coefficients have prescribed integral differences. The file proves propagation, the form of a difference of two solutions, uniqueness after normalization and integrality. [InteriorBounds.lean](../lean/InteriorBounds.lean) checks the size bound from a shared-vertex ordering and the arithmetic for paths and cycles. Build the first file in the [pinned mathlib project](../lean/geometry/lakefile.toml) and the second in Lean 4.19.0.

The Lean files do not derive these data from a geometric hull. The oriented-chain coverage lemma, the construction from links, the four-connected enumeration and the transfer of the pentagon obstruction are mathematical proofs. The concrete examples and enumeration use the programs above. See [Lean instructions and scope](../lean/README.md).

## Contributions

Nazeeh Abdul-Hadi selected the problem, designed and developed the research framework, directed the exact geometric investigation and specified the audit and formalization requirements. OpenAI Codex developed the proofs, programs, formalizations and manuscript. Independent internal Codex reviews corrected the graph order in the four-connected example and the treatment of isolated vertices and supplied the cuboctahedron and antiprism tests. The [five-connected family](../pentagons/) and its McKay source are credited separately. This is an unrefereed preprint.
