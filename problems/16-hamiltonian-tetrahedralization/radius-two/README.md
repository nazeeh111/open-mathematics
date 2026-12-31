# Hamiltonian tetrahedralizations at graph radius two

[Paper](../radius-two.pdf) · [Standalone LaTeX](../radius-two.tex) · [arXiv source](../radius-two-arxiv.tar.gz) · [Formal scope](formal.md) · [Exact coordinates and orders](wheel.md)

Choose a vertex and mark its neighbors in the **original edge graph**. Can every unmarked vertex reach a marked one by a single edge? If so, Theorem 1.1 gives a walk through a tetrahedralization on the given vertices. It visits every cell once and passes through a whole triangular face at each step. Facets may be polygons, and a diagonal drawn later in such a facet does not count toward the two-edge distance.

Theorem 1.2 gives a second construction. Add a vertex strictly beyond a triangular facet through the chosen center and strictly beneath the other facets. There is a closed walk on the new hull. One may instead prescribe any two new triangles as end contacts, with a mesh chosen for the request. For one unused triangle, the theorem controls which face of the neighboring tetrahedron the walk actually crosses. This is needed for the flat case in Section 9.

The unrestricted [TOPP 29](https://topp.openproblem.net/p29) remains open. For vertices at greater distance the site chosen in the decomposition of a five-sided patch may have no neighbor on the rim.

## Reproduce the calculations

Use Python 3.10 or newer with assertions enabled. All commands run in this directory. Each script below uses the standard library and files included here.

~~~sh
python3 -B profiles.py
python3 -B components.py
python3 -B inclusions.py
python3 -B compare.py
python3 -B strips.py
python3 -B wheel.py
~~~

* [profiles.py](profiles.py) traces pairs of paths across labeled sides. The word `0213` denotes two separate paths joining 0 to 2 and 1 to 3. It finds 22 records, 1,451 compositions, 4,288 tests for closing a four-sided patch and 197 choices of the three patches left at a red end. The 4,288 count treats the same output in different constructions separately and skips a zero first width paired with a leaf on the left inside the next piece. That combination would give the first interior site degree three.
* [components.py](components.py) uses connected components instead. It checks the 65 additional formal cases omitted in that count and tests the 61 distinct closing inputs with final width at least two. [inclusions.py](inclusions.py) checks the shorter list of sufficient profiles used in the proof. Its 243 cases with both outside pieces nonempty and 29 with a left leaf check the entire induction up to reflection.
* [compare.py](compare.py) compares all 410 local rows in the formal proof with path tracing. The numerical masks for the right auxiliary requests use opposite orientations in the two encodings. The comparison reflects those requests first.
* [strips.py](strips.py) retests the ordinary end choices and scans 608 incidence lists with 10,292 assignments of true edges and diagonals. The limits are five red sites and ten rim edges in the special strip of Section 8.
* [wheel.py](wheel.py) verifies 32 paths with 416 total visits on eight ten-vertex hulls. The [worked example](wheel.md) explains the 192 mesh checks and 19,484 tests of affine dependences. Add `--orders` to print every route.

An additional topology test uses [plantri](https://users.cecs.anu.edu.au/~bdm/plantri/). With the executable on your search path run `python3 -B spheres.py`, or supply its path as the first argument. The test uses `-c4a` for orders 6 through 13. It checks the patch decompositions for 3,168 choices of center on 443 triangulated spheres, including 17,388 openings. The theorem does not depend on these samples.

## Formal verification

Use Lean 4.19.0 with its standard library.

~~~sh
lean --trust=0 -j1 -s 40000 -DwarningAsError=true RadiusTwo.lean
~~~

[RadiusTwo.lean](RadiusTwo.lean) checks the induction for abstract patches of arbitrary finite size. [The formal guide](formal.md) gives the precise statements, encodings and kernel checks. Deriving the patches from a polytope, realizing the changes in the given geometry, selecting the apex and inserting across cuts are written arguments. There is no formal proof here of a geometric existence theorem for all convex polytopes.
