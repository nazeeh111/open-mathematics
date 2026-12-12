# Prescribed passages and simultaneous gluing

[Paper](../section-routing.pdf) · [LaTeX](../section-routing.tex) · [arXiv source package](../section-routing-arxiv.tar.gz)

The paper proves two results on the given vertices.

* In general position, on a stacked three-polytope of at least five vertices, four boundary contacts can always be routed by two disjoint paths spanning the cells. Theorem 1.1 characterizes when **only one pairing** is possible across every tetrahedralization. There are two configurations, both covered by fans on two edges. When two pairings are available, any two exterior paths with those contacts can be joined into one cycle.
* A single tetrahedron between different cycles can join **all** its neighboring cycles across full triangular sections with true edges in general position. With arbitrary coplanarities, the operation always works for one or three neighbors. The paper gives exact exceptions for two and four. The local replacement keeps the exterior paths and uses all the specified contacts. In a tree of pieces, designate pairwise nonadjacent chambers with Hamiltonian dual cycles and leave the remaining pieces as single cells. Apply the operation iteratively, checking current contacts and coordinates. One designated chamber may have a path if the goal is a path. All other facets of the ambient polytope may be polygonal.

These criteria are conditional. [TOPP 29](https://topp.openproblem.net/p29) remains open in this investigation. In particular, a simplicial hull without a separating triangle has no nontrivial decomposition by these sections.

## Replay

Use Python 3.10 or later with assertions enabled. The commands run from the problem directory and require only the standard library.

```sh
python3 sections/fan.py
python3 sections/table.py
python3 sections/obstruction.py
python3 sections/examples.py
python3 sections/four.py
```

[geometry.py](geometry.py) contains the exact three- and four-neighbor constructor `route(P, B)`. Give an ordered list of integer or rational points and a list of centers. The core is `0123` and tip `4+i` is attached opposite vertex `i`. The two used faces of that tip's cell meet the interface in edges with common vertex `B[i]` as defined in Section 5. The function checks the boundary and reads the [21 cyclic orders](routes.txt). It returns cell tuples interspersed with integers indexing the exterior paths. A `None` result requires the exceptional conditions of Theorem 5.1. Each sign preceding a four-digit word in the table refers to its increasing determinant with orientation normalized by `0123`. A dot denotes no additional determinant.

[fan.py](fan.py) checks all nine center choices for each of three two-neighbor regions. Both nonflat signs allow all choices. The five fillings in the coplanar case exclude exactly three choices.

[table.py](table.py) checks the two orbit lists, all oriented cell boundaries, memberships of the marked faces, and the cyclic orders. It also enumerates assignments of signs to the remaining determinants, including zero, pruning by all three-term Grassmann–Plücker sign identities. The enumeration can include unrealizable assignments. The table covers all 45 retained seven-point assignments and all but the stated obstruction among 7,135 eight-point assignments. The four exceptional sign lists differ only in whether one or both of two particular cells are flat.

[obstruction.py](obstruction.py) branches on signed triangular faces for the maximal list in the exception. There are 66 nonflat candidate cells and 85 complete fillings, with 77 or 70 left after removing one or both optional cells. All 85 pass exact volume and pairwise intersection checks. After four exterior path vertices are added, low degree rules out 53, edge forcing rules out 28 further cases and disconnection rules out four. Independent cycle enumeration on each original graph gives the same exclusion. The auxiliary [separation and mesh checker](../covers/verify.py) uses integer arithmetic after clearing denominators.

[examples.py](examples.py) reconstructs both coordinate lists and recovers the following certificates. It checks contacts, supporting planes, mesh intersections, volumes, incidence and traversal orders. Run with `--write` to regenerate the two JSON files.

| Full input | Verification on the full polytope |
| --- | --- |
| [12 vertices](twelve.json) | A 16-cell path through the two cycles obtained by joining three neighbors, and a separate 17-cell cycle from a common apex |
| [13 vertices](thirteen.json) | A simultaneous four-cycle join with an additional flat restoration at a quadrilateral facet, giving one cycle on 18 cells |

The eight-vertex exclusion concerns a prescribed cyclic splice. It does not extend to the unrestricted twelve-vertex question.

[four.py](four.py) implements the two-fan criterion on the hypotheses of Theorem 1.1. It independently enumerates every filling and obtains all spanning pairings by taking paths on complementary cell sets. On 31 deterministic integer examples the two calculations agree on all 8,325 sets of four marks. The test does not enter the proof for arbitrary size.

## Lean 4 and proof scope

Run from the problem's Lean directory with Lean 4.19.0. Kernel reduction of the finite tables and enumeration can take time.

```sh
cd lean
lean -s 40000 SectionRouting.lean
lean -s 40000 SectionExclusion.lean
```

[SectionRouting.lean](../lean/SectionRouting.lean) embeds the text table at elaboration. It checks the coordinates and supporting facets of the maximal example, the label orbits, the signed incidence equation for each row given its listed signs, and the exterior and internal steps of each cyclic order. [SectionExclusion.lean](../lean/SectionExclusion.lean) computes a separate signed-face search, with fixed priorities for which open triangle to use. It checks the census and the degree and connectivity outputs for the 85 augmented graphs. A search that exhausts the fuel limit produces an empty record. The checked total and histogram exclude that outcome. The mathematical interpretations of the incidence, degree and sign checks, the proof that the search is exhaustive, the geometric classification and the gluing induction are written arguments. The positive checks have no axiom dependencies. Both negative computations use only Lean’s standard propositional extensionality axiom.

Nazeeh Abdul-Hadi selected the unrestricted question, required the original coordinates and vertex set, and directed the investigation toward the marked seam obstruction, compatible endpoint data and an insertion or gluing theorem. OpenAI Codex developed the classification, constructions, proofs, software and manuscript. Independent fresh-context Codex reviews checked the two arguments and replayed the local counts. This is internal verification.

## Rebuilding

The archive contains the single `amsart` source with its bibliography and TikZ figures. In an empty directory unpack the archive and run `pdflatex -halt-on-error section-routing.tex` three times. It requires no generated figures, code or external bibliography.
