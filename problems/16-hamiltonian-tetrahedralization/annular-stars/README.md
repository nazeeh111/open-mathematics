# Marked paths through tetrahedra over two polygonal disks

The [preprint](../annular-stars.pdf) and its [stand-alone source](../annular-stars.tex) give sufficient conditions for TOPP 29 with two prescribed end faces. The general problem remains open.

## Reproduce the checks

Use Python 3.10 or later with the standard library. Run these commands here with assertions enabled.

```sh
python3 -B states.py
python3 -B cuts.py
python3 -B nested.py
python3 -B ports.py
python3 -B convex.py
python3 -B convex.py --peel
python3 -B reproduce.py
```

- `states.py` tests the 100 inclusions in the layer table and both final pairings. It also reconstructs the 36-leaf block from the one-annulus paper and checks that its state set is empty. The triangle-tree and two-row gluing arguments justify the finite computation mathematically.
- `cuts.py` checks the two cuts of a triangular annulus with a prescribed pair of outer contacts. It compares all resulting inner pairs for 38,434 labelled instances.
- `ports.py` runs the multiple-passage construction on 7,879 requests of sizes three through twelve. It tests the triangulation and the visits for the 7,847 guaranteed cases. The 32 exceptions have an analytical obstruction in the paper.
- `nested.py` constructs three nested annuli with all gaps two. It checks the exact marked order, all supporting faces and every cell pair.
- `geometry.py` implements rational sampling, strict support by depth, projection and the repeated-block examples.
- `reproduce.py` colors the polygon pair, walks the mixed triangles, constructs the two kinds of star passage and makes the direct exchanges. In the output, X and Y count replacements at the first and second rim. The column headed "pair" counts direct exchanges. The field "lock" counts initially omitted triangles blocked on all three sides.
- `convex.py` exercises the half-open interval construction with zero gaps. It uses two exactly flat quadrilaterals and three successive repairs in the second polygon. The `--peel` variant changes one diagonal of the first polygon, deletes a trivalent ear before constructing the walk and restores it at the end.
- `check.py` reads certificates without using any of these construction routines. It checks the two convex hull boundaries and the stacking inequalities, positive volumes and the original total, opposite incidences, marked faces and every step. Its additional separating-plane test checks intersection in exactly the convex hull of the shared vertices.

The displayed examples and the finite state checks are separate. The geometric proof for positive and zero gaps in Sections 2 and 3 uses no enumeration. There is no claim of exhaustive search over realizations.

## Export and replay certificates

The exporter requires a fresh output directory. These examples use the first mark in the one-block family and both versions with zero gaps.

```sh
python3 -B reproduce.py --write certificates
python3 -B convex.py --write certificates/flat.json
python3 -B convex.py --peel --write certificates/peel.json
python3 -B check.py certificates/blocks1-37.json --full
python3 -B check.py certificates/flat.json --full
python3 -B check.py certificates/peel.json --full
```

The points use positive-denominator homogeneous integer rows. A row (a,b,c,d) represents (a/d,b/d,c/d). The last point is the stacked apex. The sphere lists the triangles before stacking. The optional final list gives the boundary triangulation with the switched diagonals, still including the opening for comparison. The opening is replaced in the actual boundary by the three lateral triangles. The listed facets record the nonsimplicial faces. Each entry of the path is one tetrahedron, and the two marks are in end order.

The manuscript reports the full run with pairwise separation on all geometric examples. The default geometric replay runs exact pairwise separation on the three interval instances and the second-star example. Both zero-gap runs apply that same stronger test. The `--full` option on a single exported certificate is independent of the generator. Passing `--full` to the main generator applies pairwise separation to every reported example, with quadratic cost in the number of cells.

To compile from the source use three passes of `pdflatex -interaction=nonstopmode -halt-on-error annular-stars.tex` in the directory above. All figures are inline TikZ drawings. The external programs are optional for compilation.
