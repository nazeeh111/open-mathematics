# Four triangular contacts on a polytope with a tree mesh

[Preprint](../four-passages.pdf) · [LaTeX](../four-passages.tex) · [Self-contained arXiv package](../four-passages-arxiv.tar.gz)

Theorem 1.1 characterizes when two disjoint spanning paths must pair four prescribed true triangular facets in just one way. The convex three-polytope must have at least five vertices and admit a vertex tetrahedralization with tree dual. The test ranges over **every** tetrahedralization on those vertices. Polygonal facets may change triangulations. All signs, including equality, use the original realization.

For a splice, retain two disjoint exterior paths with four fixed contact triangles. If they exhaust the exterior, the result is a Hamiltonian dual cycle precisely when the new interior pairing differs from the exterior pairing. A rigid case works if its unique pairing already differs. This applies in particular to two cycle regions joined by a tree of tetrahedra across full triangular faces of a vertex mesh, as in Corollary 1.2. Any polygonal walls that change must be on the exterior of the ambient polytope. The [earlier seam example](../gluing/seam.md) illustrates the difficulty with a fixed choice of paths.

## Classifier

Run from the problem directory with Python 3.10 or later and assertions enabled. The programs use the standard library.

```sh
python3 flat/criterion.py flat/T.json
python3 flat/criterion.py flat/W.json
```

The JSON fields `vertices` and `marks` give the coordinates and four zero-based triples. Use integers or rational strings such as `"3/7"`. Every listed point must be a distinct extreme point. An optional `cells` field supplies a tree mesh on simplicial inputs. On a polygonal boundary the program computes an optimal tree anew. Outside the class of hulls with a tree mesh the test is inapplicable.

[tree_mesh.py](tree_mesh.py) optimizes the two counts of marked splits by dynamic programming on oriented full sections. [criterion.py](criterion.py) implements the five cases. The disjoint-axis test uses separating projections for two triangles in space. A separating facet of the difference polytope is supported by a triangle against a vertex or by two edges, so the two triangle normals and cross products of edge directions suffice. Cofaciality is tested independently. The meeting-axis test uses a closed crossing of a segment and a triangle. The classifier gives the forced pairing or certifies that at least two are attainable. It does not enumerate the attainable set for a switchable input.

## Finite proof and exact replay

```sh
python3 flat/check.py
python3 flat/certificate.py
python3 flat/polygons.py
python3 flat/examples.py
python3 flat/polytope_examples.py
```

* [windows.txt](windows.txt) contains the input rows of Table 1. Each line gives the name, original tetrahedra, flat quadruples, four exits in two pairs, and exclusion conditions. A dot means no conditions. The prefixes `+`, `-`, `g`, `l` and `=` mean positive, negative, nonnegative, nonpositive and zero. Normalize the determinant on 0123 to be positive. Extra coplanarities are allowed.
* [windows.py](windows.py) reconstructs the signed boundary and restricts sign sets by the three-term Grassmann–Plücker equations. It checks the [25 orders](switches.txt) in Table 2 and accounts for the other single-tip tests by deleting the opposite tip and extending the resulting passage. A positive order uses only strict signs already forced by these deductions.
* [check.py](check.py) enumerates oriented completions, allowing independent choices of all unresolved signs on different cells. It tests each original augmented dual by exhaustive cycle search, including those rejected by the degree and connectivity tests. There are 1,860 completed lists across the seven exclusions, with no switch. Counts on these enlarged domains can exceed the number of geometric meshes of a single realization.
* [polygons.py](polygons.py) forms all components of unmarked boundary triangles that may combine into larger facets. Of 288 patterns passing the incidence filters, 214 survive the sign calculation. The [orders](polygons.txt) switch in every one. The program verifies the exact triangulation of each affected facet by its oriented perimeter. Run with `--write` to regenerate the orders and [Lean input](boundary-kernel.txt).
* [certificate.py](certificate.py) checks [kernel.txt](kernel.txt) against the sign calculations and case files. Each input records the original oriented cells, flats, exits, guards, sign deductions with their six labels, final domains, two replacement paths when present and optional face-selection priorities. A priority only chooses the next pending face. Run with `--write` to regenerate.
* [examples.py](examples.py) checks the nine-vertex threshold family including equality, every mesh of [T](T.json) and [W](W.json), signed face balance, exact volumes, pairwise intersections and dual cycles. A second recursion and a direct search for pairs of paths on complementary cell sets verify the exclusions on these inputs. It also compares all 1,565 choices of marks on seven simplicial inputs and verifies that five examples with successive attachments on one arm switch in every ordering of the input tree. The `--write` option regenerates the JSON files.
* [polytope_examples.py](polytope_examples.py) tests the change from a strict to a flat attachment and compares all four-contact choices on 73 additional nonsimplicial inputs. It independently reconstructs each polygon from supporting planes, enumerates all boundary triangulations and all meshes, checks the tree optimization scores and compares the predicted rigidity with direct path pairs. It reuses the [integer geometry](../sections/geometry.py), [filling recursion](../sections/obstruction.py), [complementary path search](../sections/four.py) and [intersection test](../covers/verify.py).

| Instance | Oriented completions in the exclusion | Actual meshes | Switched meshes | Meshes with Hamiltonian dual cycles |
| --- | ---: | ---: | ---: | ---: |
| T | 94 | 94 | 0 | 44 |
| W | 1,219 | 597 | 0 | 84 |

Each JSON file includes one unrestricted cycle in face-adjacent order. The marked obstruction is local. Neither instance is a counterexample to [TOPP 29](https://topp.openproblem.net/p29).

## Lean 4

Use Lean 4.19.0. From this problem's directory run the following. The kernel computations can take appreciable time.

```sh
cd lean
lean -s 40000 FlatSigns.lean
lean -s 40000 FlatExclusion.lean
```

[FlatSigns.lean](../lean/FlatSigns.lean) embeds the case inputs. It checks the deductions of the sign domains, strict cell signs, signed face incidence, exit ownership and both path orders. The polygonal rows allow changes only on listed facets. [FlatExclusion.lean](../lean/FlatExclusion.lean) enumerates restrictions of the seven negative rows after omitting cells that already own two contacts of one original pair. Their counts are 8, 7, 30, 23, 50, 55 and 280. A 24-level bound returns a failing record if exhausted. The graph tests force edges at vertices of degree two, reject degree defects and disconnection, and test the remaining cyclic orders. The kernel checks use no problem-specific axioms or proof holes.

[FourContactGeometry.lean](../lean/geometry/FourContactGeometry.lean) uses the [pinned mathlib revision](../lean/geometry/lakefile.toml). In the initialized `lean/geometry` project run `lake env lean FourContactGeometry.lean`. It proves a continuous path separation lemma for the four supporting halfspaces in barycentric coordinates, the weak scalar feasibility criterion, the terminal determinant bound, the strict minor inequality in the seven-vertex replacement and the planar determinant identity. Its audit reports only propositional extensionality, classical choice and quotient soundness.

These checks leave the reduction of arbitrary meshes to the local cases, the geometric interpretation of the certificates, the exhaustive generation of polygonal patterns, the changed wall triangulations and the correctness proof of the search procedures to the paper and supplementary replay. There is no Lean proof of the unrestricted problem.

## Authorship, review and rebuilding

Nazeeh Abdul-Hadi selected the problem, required the given vertices and exact face-adjacency interpretation, directed the work toward the seam obstruction and gluing with compatible endpoints, and requested a separate all-mesh audit, formal checks and the publication package. OpenAI Codex developed the arguments, code, formalizations and manuscript. Independent fresh-context Codex reviews found the supporting-quadrilateral exception in the disjoint-axis test, a change of owner that makes an initially strict attachment flat, and the repeated-site bug covered by the regression tests. An independent exact-cover calculation reproduced the seven exclusion counts. These were internal reviews. No external peer review or priority claim is implied.

The archive contains one `amsart` source with its bibliography and TikZ figure. In an empty directory unpack it and run `pdflatex -halt-on-error four-passages.tex` three times. The source contains the complete finite algorithms and data defining the cases. The supplementary scripts are optional for compilation.
