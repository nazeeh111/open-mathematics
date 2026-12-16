# Repairing a punctured traversal at three vertices of degree five

[Preprint](../punctured-traversals.pdf) · [LaTeX](../punctured-traversals.tex) · [Self-contained submission archive](../punctured-traversals-arxiv.tar.gz)

Delete the central cell of the ten-cell cone in Figure 1. A traversal of the remaining nine cells, with both ends of every visit specified on the boundary, can use one, two or three visits. When all spokes at the three interior vertices are true edges and the three tips opposite the central edges are strictly convex in projection, the sharp sufficient sizes are 12, 13 and 14 cells. Three visits have a precisely specified exception. In it, three coplanar quadruples are forced. Only four matchings of the six contacts are available, and exactly one exterior matching prevents joining to a cycle.

In Section 7, a Tutte path gives a sufficient condition for a Hamiltonian path with one or two prescribed contacts and an application to gluing through a true triangular section. The condition requires a choice of regions that do not overlap for well-separated omissions. It allows polygonal facets. It leaves the unrestricted question open.

## Reproduction

From the parent problem directory use Python 3.10 or later with assertions enabled. Both checks use the standard library.

```sh
python3 punctures/verify.py
python3 punctures/audit.py
```

[The inputs](data.py) are integer homogeneous rows. Divide the first three coordinates by the indicated positive linear form. Lower-case `p` denotes the apex. The six ports 0 through 5 are its cones on the successive sides of `AXBYCZ`, starting with `AX`. In [the visit table](visits.txt), each sign refers to the letters in the printed order. Slashes separate paths. Each line of a filling list gives the tetrahedra, a vertical bar and every attainable pairing of all six ports. An empty pairing field means that no such partition exists. Shorter requests are tested separately.

| Input and full list | Nonflat local tetrahedra | Fillings | Minimum for 05 | Minimum for 01/25 | Minimum for 01/23/45 |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Aligned](aligned.txt) | 207 | 101 | 12 | 12 | impossible |
| [Sharp](sharp.txt) | 210 | 224 | 12 | 12 | 14 |
| [Two visits](two.txt) | 209 | 361 | 12 | 13 | 12 |
| [Reflex](reflex.txt) | 210 | 221 | 12 | 12 | impossible |

[verify.py](verify.py) reads all 16 rows from the LaTeX appendix and compares the words, signs and path breaks with the visit table. It checks signed cancellation, uniqueness, incidences and all prescribed joins. It constructs the oriented boundary directly from the ten original cells. For each input it recomputes all supporting facets and all zero determinants, enumerates completions by branching on oriented triangular faces, and searches for disjoint orders with prescribed contacts. It compares the generated lists byte for byte. Use `--emit` to regenerate the four lists. As a separate check, the program discards an edge if its projected direction at one end is outside all sectors there. Indeed, the projection of any incident segment in the region must lie in the union of the projected base triangles, and a small neighborhood of that end meets only incident triangles. Two nonnegative signed area tests characterize the closed sector of each incident triangle. This reduces the four candidate counts to 62, 65, 84 and 69, respectively. Repeating the enumerations on these smaller lists gives the same fillings.

[audit.py](audit.py) independently reconstructs the local convex hulls over the rationals. It fixes the three complementary cones and uses the [affine circuit enumerator](../obstruction/enumerate.py) to find all compatible completions and checks volume and equality of the lists. In place of extending an order one cell at a time it chooses dual edges with the required degrees and rejects cycles. It compares all six-port matchings and recomputes the minima in the table.

For the three thirteen-vertex hulls the latter checker also tests the full dual of every filling with the six exterior cells fixed. There are no Hamiltonian paths with that restriction in the aligned or reflex cases. In the sharp case there are 45 successful fillings, six with 14 cells in the region. Both checkers verify unrestricted orders obtained by changing the exterior and by coning from another apex. This rules out all three examples as counterexamples to the original question. Excluding all fillings of the fixed region is a different assertion.

## Lean 4

From the parent problem directory use Lean 4.19.0 and the pinned mathlib revision for the last file.

```sh
cd lean
lean -s 40000 ThreeStarTemplates.lean
out=$(mktemp -d)
export LEAN_PATH="$out"
for m in Base Aligned Sharp Two Reflex Census
do
  lean -j 1 -s 40000 -o "$out/ThreeStar$m.olean" "ThreeStar$m.lean" || exit 1
done
unset LEAN_PATH
cd geometry
lake build ThreeStarGeometry
```

* [ThreeStarTemplates.lean](../lean/ThreeStarTemplates.lean) reads the signed visits into a closed term. The kernel checks the 16 incidence and traversal calculations, including the shorter concatenations. A second theorem verifies the two possible cyclic assignments of blocked sides from the charge constraints.
* [ThreeStarGeometry.lean](../lean/geometry/ThreeStarGeometry.lean) checks real inequalities in the projective frame for the last three-visit cases, a central determinant sign in the exceptional case and the final comparison for two visits. The verification used the compiled modules of the pinned mathlib revision.
* [ThreeStarBase.lean](../lean/ThreeStarBase.lean) defines an inductive path relation and proves that any such path passes the search with its degree tests. Separate modules apply the sector test to the integer rows and enumerate the [aligned](../lean/ThreeStarAligned.lean), [sharp](../lean/ThreeStarSharp.lean), [two-visit](../lean/ThreeStarTwo.lean) and [reflex](../lean/ThreeStarReflex.lean) lists. [ThreeStarCensus.lean](../lean/ThreeStarCensus.lean) imports the four checked results. It excludes an order with the exterior 05/12/34 opened at 05 for all 101 aligned and 221 reflex fillings, and below 14 cells in the 224 sharp fillings. It excludes 05 below 12 cells in the sharp case and 01/25 below 13 cells in the 361 two-visit fillings. In the latter test a directed connection from 1 to 2 enforces the specified pairing. For memory management the elaborator proposes batches. The kernel checks the batches against the entire computed list, their traversal exclusions and the counts. A depth overrun would create an empty row, which is explicitly excluded. The census takes the longest. The separate modules let a repeated run reuse the completed checks in the same output directory.

These are separate checks. The passage from geometric fillings to the enumeration, the support and angular arguments, the proof of the full exceptional class, the construction of the sharpness examples and the global assembly are outside the formalization. No Lean theorem asserts a universal solution. The checked declarations use only subsets of `propext`, `Classical.choice` and `Quot.sound`.

## Contributions

Nazeeh Abdul-Hadi selected the unrestricted vertex-only question and directed the investigation of marked contacts, exact geometry, exclusions over every admissible mesh, independent audit and formal verification. OpenAI Codex developed the arguments, examples, checkers, Lean files and manuscript. A fresh internal review supplied the shorter fourteen-cell construction and a sharp example. Further independent internal checks addressed the shorter visits, the Tutte application and the printed certificates. No external peer review or arXiv submission is claimed.
