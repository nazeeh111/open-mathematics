# Verification record for the illustrated papers

[Reader’s guide](guide.md) · [Full list of results](README.md) · [Formal proofs and limitations](lean/README.md)

The target is a tetrahedralization on the given vertices of each convex three-polytope. The examples below test theorem hypotheses, the limits of specific strategies and positive constructions. A failure at a chosen apex or with fixed end faces cannot establish a negative answer to [TOPP 29](https://topp.openproblem.net/p29).

## Rebuild a paper

Each archive contains exactly its paper’s single `.tex` file. The figures and bibliography are part of that source. Select the code link for the separate exact examples or finite computations.

For example, from this directory with TeX Live installed, the following builds the nonagon paper in a fresh directory. The fixed epoch makes the direct and archive builds comparable on the same installation.

~~~sh
out=$(mktemp -d)
tar -xzf nonagon-arxiv.tar.gz -C "$out"
cmp nonagon.tex "$out/nonagon.tex"
(
    set -e
    cd "$out"
    export SOURCE_DATE_EPOCH=1798416000 FORCE_SOURCE_DATE=1
    for pass in 1 2 3; do
        pdflatex -shell-restricted -interaction=nonstopmode -halt-on-error nonagon.tex
    done
)
~~~

For this release, each source and each extracted archive was built separately using pdfLaTeX in TeX Live 2026. Both builds gave identical PDF bytes on that installation. The final logs had no warnings, missing characters or overfull or underfull boxes. Font embedding was checked and each page was inspected after rendering. Other installations can change PDF bytes. The [SHA-256 list](illustrated.sha256) covers the 72 PDFs, sources, archives, their companion directories, the guide figures and the new Lean sources and replay programs. From this directory run `shasum -a 256 -c illustrated.sha256`.

| Paper | Pages | Figures | Reproduction instructions |
| --- | ---: | ---: | --- |
| [blocked-triangles](blocked-triangles.pdf) | 22 | 4 | [rooted-polygons](rooted-polygons/) |
| [prescribed-corners](prescribed-corners.pdf) | 18 | 4 | [corner-pairs](corner-pairs/) |
| [two-apices](two-apices.pdf) | 15 | 4 | [twin-apex](twin-apex/) |
| [nonagon](nonagon.pdf) | 20 | 4 | [nine](nine/) |
| [long-strips](long-strips.pdf) | 18 | 6 | [strip-cycles](strip-cycles/) |
| [angular-fans](angular-fans.pdf) | 18 | 5 | [angular](angular/) |
| [convex-rings](convex-rings.pdf) | 13 | 4 | [ring-exchange](ring-exchange/) |
| [repair-radius](repair-radius.pdf) | 23 | 4 | [radius](radius/) |
| [contour-switches](contour-switches.pdf) | 20 | 6 | [contours](contours/) |
| [one-layer](one-layer.pdf) | 17 | 4 | [paired-rims](paired-rims/) |
| [saturated](saturated.pdf) | 20 | 4 | [saturated-sites](saturated-sites/) |
| [colored-stars](colored-stars.pdf) | 17 | 4 | [color-patches](color-patches/) |
| [zipper-cycles](zipper-cycles.pdf) | 12 | 4 | [zipper](zipper/) |
| [blocked-walls](blocked-walls.pdf) | 17 | 4 | [blocked-walls](blocked-walls/) |
| [corner-intervals](corner-intervals.pdf) | 22 | 6 | [fan-labels](fan-labels/) |
| [three-turns](three-turns.pdf) | 34 | 11 | [three-turns](three-turns/) |
| [edge-budgets](edge-budgets.pdf) | 17 | 4 | [edge-budgets](edge-budgets/) |
| [equator-layers](equator-layers.pdf) | 37 | 6 | [equator](equator/) |
| [chambers](chambers.pdf) | 34 | 10 | [paired-chambers](paired-chambers/) |
| [closing-strips](closing-strips.pdf) | 19 | 8 | [closing](closing/) |
| [even-strips](even-strips.pdf) | 30 | 6 | [even-strips](even-strips/) |
| [two-round-caps](two-round-caps.pdf) | 23 | 5 | [two-round-caps](two-round-caps/) |
| [perimeter](perimeter.pdf) | 10 | 2 | [deep-chambers](deep-chambers/) |
| [exterior-paths](exterior-paths.pdf) | 21 | 7 | [exterior-paths](exterior-paths/) |
| [paired-fans](paired-fans.pdf) | 12 | 3 | [paired-fans](paired-fans/) |
| [paired-ears](paired-ears.pdf) | 16 | 5 | [paired-ears](paired-ears/) |
| [local-mergers](local-mergers.pdf) | 12 | 3 | [local-mergers](local-mergers/) |
| [annular-stars](annular-stars.pdf) | 27 | 10 | [annular-stars](annular-stars/) |
| [face-choices](face-choices.pdf) | 16 | 4 | [face-choices](face-choices/) |
| [contour-leaves](contour-leaves.pdf) | 21 | 5 | [leaf-switches](leaf-switches/) |
| [bipolar-cuts](bipolar-cuts.pdf) | 28 | 5 | [bipolar](bipolar/) |
| [angular-turns](angular-turns.pdf) | 17 | 5 | [angular-turns](angular-turns/) |
| [three-links](three-links.pdf) | 23 | 8 | [three-links](three-links/) |
| [retained-cones](retained-cones.pdf) | 15 | 4 | [retained-cones](retained-cones/) |
| [one-omission](one-omission.pdf) | 26 | 6 | [one-omission](one-omission/) |
| [exterior-loss](exterior-loss.pdf) | 11 | 3 | [exterior](exterior/) |
| [paired-sections](paired-sections.pdf) | 17 | 5 | [paired-sections](paired-sections/) |
| [prefix-loss](prefix-loss.pdf) | 7 | 2 | [prefix-loss](prefix-loss/) |
| [placing-trails](placing-trails.pdf) | 8 | 2 | [placing-trails](placing-trails/) |
| [axial-ends](axial-ends.pdf) | 10 | 2 | [axial-ends](axial-ends/) |
| [opposite-stars](opposite-stars.pdf) | 9 | 2 | [opposite-stars](opposite-stars/) |
| [nonconvex-stars](nonconvex-stars.pdf) | 12 | 3 | [nonconvex-stars](nonconvex-stars/) |
| [checkerboard-caps](checkerboard-caps.pdf) | 13 | 5 | [checkerboard-caps](checkerboard-caps/) |
| [all-apices](all-apices.pdf) | 16 | 5 | [all-apices](all-apices/) |
| [paired-cycles](paired-cycles.pdf) | 26 | 7 | [paired-cycles](paired-cycles/) |
| [vertical-span](vertical-span.pdf) | 16 | 7 | [vertical-span](vertical-span/) |
| [prescribed-exits](prescribed-exits.pdf) | 15 | 6 | [prescribed-exits](prescribed-exits/) |
| [cactus-meshes](cactus-meshes.pdf) | 16 | 8 | [cactus-meshes](cactus-meshes/) |
| [fan-patches](fan-patches.pdf) | 23 | 6 | [fan-patches](fan-patches/) |
| [window-meshes](window-meshes.pdf) | 23 | 10 | [window-meshes](window-meshes/) |
| [cap-turns](cap-turns.pdf) | 17 | 4 | [cap-turns](cap-turns/) |
| [branching-edges](branching-edges.pdf) | 16 | 6 | [branching-edges](branching-edges/) |
| [mixed-wedges](mixed-wedges.pdf) | 23 | 8 | [mixed-wedges](mixed-wedges/) |
| [paired-seams](paired-seams.pdf) | 20 | 3 | [paired-seams](paired-seams/) |
| [four-connected-loss](four-connected-loss.pdf) | 21 | 8 | [four-connected-loss](four-connected-loss/) |
| [radius-two](radius-two.pdf) | 23 | 10 | [radius-two](radius-two/) |
| [deeper-layers](deeper-layers.pdf) | 24 | 10 | [deeper-layers](deeper-layers/) |
| [changing-centers](changing-centers.pdf) | 17 | 7 | [changing-centers](changing-centers/) |
| [blue-forests](blue-forests.pdf) | 23 | 11 | [blue-forests](blue-forests/) |
| [bent-layers](bent-layers.pdf) | 20 | 10 | [bent-layers](bent-layers/) |
| [blue-cacti](blue-cacti.pdf) | 26 | 9 | [blue-cacti](blue-cacti/) |
| [contracted-stars](contracted-stars.pdf) | 20 | 11 | [contracted-stars](contracted-stars/) |
| [polygon-blocks](polygon-blocks.pdf) | 19 | 7 | [polygon-blocks](polygon-blocks/) |
| [pentagonal-reduction](pentagonal-reduction.pdf) | 21 | 10 | [pentagonal-reduction](pentagonal-reduction/) |
| [one-retained](one-retained.pdf) | 21 | 8 | [one-retained](one-retained/) |
| [five-trees](five-trees.pdf) | 15 | 5 | [five-trees](five-trees/) |
| [pentagonal-gluing](pentagonal-gluing.pdf) | 33 | 7 | [pentagonal-gluing](pentagonal-gluing/) |
| [pentagonal-insertions](pentagonal-insertions.pdf) | 22 | 5 | [pentagonal-insertions](pentagonal-insertions/) |
| [adjacent-rim](adjacent-rim.pdf) | 15 | 4 | [adjacent-rim](adjacent-rim/) |
| [square-forests](square-forests.pdf) | 20 | 6 | [square-forests](square-forests/) |
| [forest-extensions](forest-extensions.pdf) | 28 | 9 | [forest-extensions](forest-extensions/) |
| [visibility](visibility.pdf) | 19 | 6 | [visibility](visibility/) |
| **Total** | **1395** | **421** | |

## Which computations enter a proof?

* **Nonagon.** The signed incidence proof is followed by a finite induction on boundary choices. The JavaScript and Python programs independently checked 493,968 combinations of core cases and target sets. The 54 small disks and the two integer polytopes are separate tests. The degree-eight result requires exactly six **consecutive** odd neighbors.
* **One triangular annulus.** The finite induction uses sets of matchings across five contacts. The programs check the closures, the sharp examples and the obstruction that can be repeated. The statement for arbitrary sizes uses the inductive argument in the paper.
* **Three-colored disks.** The icosahedron proof needs a finite check of the geometry, colorings and possible passages. The count covers 270 combinations of coloring and disk types. Missing entries in a sufficient test need not rule out the turn. The two sharp bounds use separate witnesses.
* **Blocked triangles and two apices.** The 24-site and eight-vertex counts concern specific inputs. The former checks all 21 feasible single exchanges. The latter checks 128 meshes and the obstruction within the seven allowed insertions. All 128 meshes have an unrestricted path. The unbounded constructions have written proofs.
* **Repair radii and contours.** The proofs use explicit finite starting configurations. The repair checks include a 395-vertex hull, both path orders, the two separate local repairs, and the certificates for the first possible radii. The two contour examples each use 107 vertices and 212 cells in the final order. One has three quadrilateral facets. The one-round lower bound is at the specified apex.
* **Long strips, convex rings, prescribed corners, angular fans and saturated projections.** The general arguments are mathematical proofs. The programs check particular hulls, orientations, transitions, counts and geometric replacements. For the long-strip examples the checker also rejected all 21 deliberately damaged inputs. The periodic fan inequalities have an explicit finite arithmetic verification in the paper.

* **Spanning polygons.** The constructive proof is independent of the sample size. The program tests 20,700 choices of turn, all eight remaining pivot choices and the example on 24 sites. It rejects an opening label outside the opening and disabled Python assertions.
* **Forced loss of walls.** The proof needs the two finite exclusions in Lemma 3.1. The matching check and a separate enumeration on the printed triangles agree. The program checks the 115-vertex example and the assembled examples on 241, 355 and 697 vertices. The repeated layers give the result at every size in the family.
* **Corner intervals.** The Hall bound and the interval formulas have general proofs. The tests include 12,647 cycles and more than four billion family checks. The fixed starting example for the lower bounds uses an explicit small graph. Exact coordinates and both flip orders were checked for $k=1,2,3,5$. The lower bounds on the family use the distance and adjacency argument in the paper.

* **Three pairs of end faces.** The sharp uniform counts for one change are 10,210 of 10,252 original openings and 15,336 of 15,378 marked links. A marked link must work at every position in its expanded strip. The two sets of 42 exceptions have different meanings. Each link obstruction uses one position in a three-column strip. A separate enumeration checks 3,219 modified duals. Exact tests with twelve moving apices verify 144 walks and 70,366 cell intersections. The [27-vertex optimum](three-turns.pdf#page=28) ranges over all meshes serving the three pairs. Two searches use oriented boundaries of the lost cells and compatibility of tetrahedra, respectively.
* **Even strips.** The proofs lift finite words to arbitrary lengths in the given catalogue. The tests check 123,024 individual requests for each parity, 140 exceptional choices and 732,288 choices of an old opening and a distinguished even strip. The [eight-column obstruction](even-strips.pdf#page=17) keeps the exterior fixed. The [coplanar obstruction](even-strips.pdf#page=27) requires a mesh with two disjoint row paths as well as a separate spanning passage. Neither excludes a different exterior walk.
* **Closing strips.** The length bounds have general proofs. Tests reconstruct 41,064 switch choices, 5,355 simultaneous movements and 270 cap cycles. The exact examples have 234 and 235 vertices. The [Lean checks](closing/StripClosing.lean) cover eight local assertions.
* **Two rounds.** The checker reads the two disk tables and long orders back from the LaTeX source. The permitted choices attain maximum degree 165 on an example with 12,343 sites. Exact tests include an 84-vertex example with three simultaneous insertions and a 289-vertex example with nine.
* **Chambers.** The coloring, routing and geometric arguments apply under the hypotheses of the paper. Tests include layouts through nine boundary sites, arbitrary positions of the specified contacts in short ladders, an example where a fixed perimeter cannot be used, and exact paths on 39 and 37 cells when the perimeter choice is relaxed.
* **Prescribed perimeters.** The path proof uses a Tutte path. The examples use rational supporting planes and direct search, including all 60 choices of two ends and a third required visit in the first six-sided chamber.
* **Two specified vertices.** The lower bound uses the seven-row matching table in Lemma 3.1. The larger enumeration proves the separate minimality statement in Theorem 3.2. Tests of the paths, interior edges and rational liftings supplement proofs for all parameters.
* **Equators.** The certificate tests the local link criterion, the six-site witness and the sign assignments through seven sites. For the distance bounds, two finite exclusions on one fourteen-site block allow changes across its interfaces. The lifting and joining arguments give arbitrarily many blocks. The additional replay checks two boundary cycles in a construction on 1,601 sites.

The [formal checks](lean/README.md) include a theorem on real coordinates constructing the mesh from a marked cycle, the affected regions and the order of all output cells. The finite Lean checks establish availability of a selection given geometric constraints. All three generated data files were regenerated from the published inputs and compared byte for byte.

## What the exterior path calculations establish

* **Boundary classification.** The [enumerator](exterior-paths/) tries 11,797 lists on 301 boundaries. It checks 2,472,825 partial matchings of actual triangular facets, including 461,603 on polytopes with polygonal facets. The proof that the accepted lists work in every realization uses their boundary triangles and oriented cancellation. The two exceptions are settled separately by geometric arguments. The [picture](figures/contacts.png) is one particular filling, so it cannot replace those arguments.
* **General position.** A separate calculation begins with signs of determinants. At order eight, 4,788 formal sign types leave 4,743 realized types after the infeasibility certificates and coordinate witnesses. The 665,027,430 realized type and matching pairs count all orders from four through eight. The proof for exact coplanarities does not require treating the configurations as generic.
* **Contact bounds.** [Two Lean proofs](exterior-paths/lean/) for the marked eight-site example establish the same strict shortfall in contacts. The ten Lean source and test files were checked at trust level zero. An independent search found 128 fillings under the stated constraints. The numerical search is unnecessary for either capacity bound. The fourteen-site check gives orders with each exterior cell in turn as the sole loss.
* **Joining passages.** [Two cones](paired-fans/), [adjacent ears](paired-ears/) and [local mergers](local-mergers/) have separate geometric hypotheses. The merger tests include an exhaustive search allowing inverse flips. The strict five-flip upper bound does not extend to a planar rim. The [annular](annular-stars/) and [face choice](face-choices/) computations test their respective boundary prescriptions. The proof for an arbitrary number of patches uses the associated gluing argument.
* **Surface and projection tests.** The [leaf example](leaf-switches/) has seven fillings of the specified support. The obstruction fixes both contacts. [Bipolar cuts](bipolar/) optimizes with a prescribed orientation and retained sides. [Angular order](angular-turns/) fixes the incident end triangles. For [three exceptional links](three-links/) the incidence and winding arguments prove the graph statements. The finite checks test the criteria, conversion to a solid and the limitation of endpoint rotations.
* **Cost of preserving earlier cells.** The examples for [retained cones](retained-cones/), [one omission](one-omission/), [loss outside an edge](exterior/), [prescribed sections](paired-sections/) and [prefixes](prefix-loss/) use different sets of protected cells. Their lower bounds quantify over the alternatives specified in each paper. [Placing trails](placing-trails/) allows a second visit to a cell.

The [angular development](lean/angular/) builds 75 project files with Lean 4.19.0 at trust level zero using the pinned Mathlib environment. The 25 angular modules and their consumer yield 537 reports covering 533 distinct declarations. The reports use only standard Lean axioms. The 444 specializations are conditional statements about finite tables. The spatial results also require the labeled surface and branch hypotheses. The formal proofs do not construct all the required cycles.

## Fans, caps and a free choice of apex

* **End triangles.** The [fan checks](axial-ends/) enumerate 150,500 partial matchings through six sectors. The spatial examples check strict supports and the full dual for every possible central filling avoiding the pole edge on ten vertices, at the three indicated parameter values. The continuous assertion uses the determinant inequalities in the proof.
* **Opposite faces.** The [edge-star programs](opposite-stars/) check rational families through 17 sectors and enumerate all fillings for six through eleven. The lower bound on the number of flips and three local counting steps have a separate [Lean scope](lean/README.md#opposite-faces-of-an-edge-star).
* **A nonconvex region in a convex polytope.** The [independent local test](nonconvex-stars/) starts with four-element vertex subsets. It leaves seven possible local configurations and tests path exits without fixing the old cycles. The global argument counts how many of these regions can survive unchanged. The construction checks include all 44 witnesses for the indicated sizes and budgets.
* **Checkerboard markings.** The [cap programs](checkerboard-caps/) check the marked paths, crossing signs and example meshes, with and without coplanarities. The paper proves separate minima for total and exterior loss and the possible splits at the minimum total cost. For multiple paths it does not optimize every weighted sum.
* **Every initial apex.** The [local and global replays](all-apices/) include a 626-vertex example with nine quadrilateral facets and an 877-vertex example in general position. They check the path and cycle constructions for the indicated initial diagonals. The lower bounds for all apices and all facet triangulations are arguments in the paper. The proof of the round bound checks every possible set of four vertices for a pyramid move.

## Closing prescribed paths, fan costs and vertex insertions

All 57 pages and 20 figures of these three articles were inspected after rendering. The direct and archive builds matched byte for byte. The sources include the vector drawings and references. Checks were run again from independent copies of the release directories.

* [Closing paths](paired-cycles/) includes the packet enumeration, signed filling search, small strict and degenerate examples, and both the reference and faster constructors. For the hexagon the signed search tests 40,466 completed lists over 547 words. For the heptagon the sign check covers 68,405 words including the all-zero word. Independent review used separate pole triangulations and cycle search, signs on exact lifts and pairwise cell tests for the illustrated polytope with a quadrilateral facet. The closure criterion prescribes a particular kind of pairing.
* [Linear fans](vertical-span/) includes a second enumeration of 6,492 augmented graphs and exact checks on a family with quadrilateral facets. Its obstruction concerns a specified rule for continuing exterior paths. The [block replacement theorem](paired-cycles.pdf#page=22) saves more information and permits a reduction on the example.
* [Prescribed vertex insertions](prescribed-exits/) tests the local orders and the supporting planes, connectivity and adjacencies in the rational examples. The calculation in the proof uses separate integral factors for the horizontal and vertical coordinates. A local insertion requires its two contacts to be available in the exterior order.

The [Lean record](lean/README.md#closing-paths-on-a-rim) identifies the signed certificates and the separate combinatorial results on linear fans. The analytic reductions and the general TOPP question remain outside these formal statements.

## Inserting a cactus and passing through a polygon

The [cactus checks](cactus-meshes/) construct seven exact cycle meshes and test 144 directed passages. The examples include a 24-vertex polytope with a quadrilateral facet. Its initial mesh has 31 cells, and the construction gives a cycle on 34 cells. The verifier checks face incidence, volume, the order and pairwise intersections, with 109,122 pair checks over the example runs. The [additional tests](cactus-meshes/stress.py) run with `python3 -B stress.py` in that directory. They include facets of all sizes from four to seventeen and 96 insertions into a host whose input dual is not a cactus. The [Lean file](cactus-meshes/CactusMesh.lean) proves the recurrences for the size bounds.

The [polygon patch programs](fan-patches/) enumerate strip histories through six sites, check the seven-site obstruction and verify constructions at fixed coordinates. The four exceptional abstract histories at six sites require the geometric exclusion in the proof. The depth and work programs test schedules and bounds. The proofs in the paper handle arbitrary lengths. An independent internal check compared signed faces and upward sequences of flips on 1,284 small instances and checked the moment-curve construction at powers of two through 4,096 sectors.

## Two interior edges per cell, prescribed turns and insertion

The three papers have separate [Lean checks](lean/README.md#two-interior-edges-per-cell-and-two-insertion-problems). Each directory also contains an independent calculation. Run Python with assertions enabled.

* **Windows and pinches.** The [article examples](window-meshes/) use the published cactus code to verify 310 meshes and 26,184 pairs of cells. The [independent circuit test](window-meshes/circuits.py) uses minimal affine dependencies to check intersections. From that directory run `python3 -B circuits.py`. It tests 587 meshes with 216,871 circuit checks and 131 ordered walks, including 18 flat insertions at a window.
* **Matched subdivisions.** The two minima for losing one, two or three turns are 19, 27, 45 triangles and 3, 4, 7 even strips. The [path calculation](cap-turns/) and [color calculation](cap-turns/coloring.md) have different states and agree on both rows. The latter stabilizes in eleven rounds for each cost. Both use the short-strip reduction proved in the paper. Separate geometric checks include 104-vertex realizations with zero through four quadrilateral facets.
* **Earlier cells.** The [full replay](branching-edges/) reaches 474 vertices, 832 cells and 144 separating triples used in the proof. The [sign check](branching-edges/signs.py) evaluates 544 distinct determinant polynomials for the local insertion. The [subset test](branching-edges/subsets.py) compares both inequalities with generated orders on a cube, a tetrahedron with four added tips and a triangular prism. It makes 48,240 comparisons with earlier meshes and 16,668 using the final mesh alone. Run `python3 -B signs.py` and `python3 -B subsets.py` there. These are independent checks of examples and local signs, separate from the general bounds.

## Wedges, marked joins and four-connected insertions

The linked directories give replay commands with Python assertions enabled. The [Lean scope](lean/README.md#wedges-joins-and-the-cost-of-insertion) separates the verified deductions from the geometric arguments.

* [Mixed wedges](mixed-wedges/) checks 183 rational wedges, including 90 straight ones, in 976 meshes with 54,883 pair checks. Six examples with attached trees and one pentagonal example use 8,918 and 361 further pair checks. At one marked corner the fixed boundary permits four fillings but zero successful orders. Changing one boundary diagonal gives an eleven-cell cycle.
* [Paired seams](paired-seams/) checks the strict and flat crossings, the construction with one opposing cell and the finite obstructions. Two calculations agree on the 72 lists in Table 1. Appendix A excludes all 225 residual lists in the indicated cases. The eleven-vertex example has 0, 7, 3 and 9 successful fillings for the four choices of boundary diagonals in the order printed on page 19.
* [Degree-four insertion](four-connected-loss/) tests hulls of 54, 112 and 170 vertices. In the same directory run `python3 -B arms.py` to check the arm construction with a separate coordinate generator and `python3 -B compatibility.py` for a local compatibility test on the published labels. The former tests 15 configurations including flat hosts. The latter uses the determinant oracle from the article and checks possible cells without requiring any particular sequence of flips. The infinite lower bound uses the separation proof in the article.

## Two layers and a flat junction

[Radius two](radius-two/) gives exact replay commands, including the [kernel check](radius-two/formal.md). Both builds used the same 23-page source with ten vector figures. The path-tracing and connected-component calculations agree on 22 records and 1,451 compositions. The program [printed.py](radius-two/printed.py) independently parses the three printed tables, compares all alternatives against named physical sides, and checks the 410 Lean transition rows. The decomposition test uses 443 triangulated spheres of orders six through thirteen. Neither this sample nor the coordinate examples are the induction on polytope size.

For additional independent checks, run these commands in [the companion directory](radius-two/) with assertions enabled. The last three programs use the [exact mesh auditor](cactus-meshes/audit.py).

~~~sh
python3 -B printed.py
python3 -B geometry.py
python3 -B junction.py
python3 -B octahedron.py
~~~

[geometry.py](radius-two/geometry.py) checks near alignments down to a displacement of $2^{-500}$. It also reconstructs the coordinates of the [eight ten-vertex examples](radius-two/wheel.md) and independently checks all 32 printed paths, with 2,504 pair tests. [junction.py](radius-two/junction.py) tests both positions of the chord at the upper pair and both positions of the later crossing. [octahedron.py](radius-two/octahedron.py) checks two strict pivots and the two choices of aligned diagonal at a watched face. The latter two tests include 148 mesh checks and 2,338 tetrahedron-pair checks.

## Third-layer vertices and different centers at four-cycles

The [third-layer programs](deeper-layers/) rebuild the transfer tables using two algorithms. The search on 1,150 states gives 54 needing a stronger certificate. A reduction to 290 words handles arbitrarily many sectors. Of these words, 19 use the central quadrangle, 266 pass individual orientation tests and five use a joint test. The checker counts distinct boundary sites receiving a charge. Two incoming sides to the same site count once. The independent computation also reproduces the 44,216 quadrangle substitutions and 20,374 open bands.

The [icosahedron calculation](deeper-layers/icosahedron.py) excludes one of eight local requests with the outer cells fixed. It enumerates four signed candidates and shows how to supply the missing request by a change crossing the boundary. This example has no obstruction to an unrestricted traversal.

The [changing-centers programs](changing-centers/) recover the 11,914 central quadrangle products. The ordered tree calculation stabilizes in eleven passes with 1, 1, 9 and 168 inclusion-minimal profiles. It verifies 532 final joins. Example chains reach 714 vertices. The [Lean record](lean/README.md#three-layers-and-changing-centers) specifies exactly which calculations have been formalized.

## Forests and crossings

The two [forest checks](blue-forests/) reconstruct the alternatives by matching products and by colorings. Both obtain 825 tables, 99,000 transitions, 229 minimal child tables and 203 minimal safe tables. The calculation accepts no unresolved branch at its depth limit. It includes 24 final cases requiring the two-omission test. A separate enumeration reproduced all 32,205 red bands. [The 17-vertex example](blue-forests/seventeen.py) distinguishes a failure for a fixed mesh from a cycle obtained after changing a diagonal of a quadrilateral facet.

The [crossing programs](bent-layers/) verify the printed paths, the three-arm construction and [one integer realization](bent-layers/coordinates.py) on 862 vertices. The realization has 1,720 strict triangular facets. Its traversal uses 1,715 positive cells with 1,714 shared triangles in order. The six loads are 5, 5, 5, 5, 4, 4 up to permutation. The proof of the lower bound for all sizes uses the displacement argument in the paper. See the [Lean scope](lean/README.md#forests-and-crossings) for both papers.

## Triangles beyond two layers

The [primary checker](blue-cacti/check.py) repeats the needed pure-chain calculations from [the forest argument](blue-forests/). The [separate C++ program](blue-cacti/independent.cpp) verifies the new cases using vertex colorings and triangle incidences. The 35,136 tests on pairs of pure arms include eight in which the alignment argument is used. The calculation for one pure and one mixed arm reduces 424 products to 34 distinct records requiring an additional search. The two kinds of triangular opening give 53,157,376 and 54,867,424 combinations of tables. The [scope statement](blue-cacti/) distinguishes these finite checks from the geometric induction and the five axiom-free Lean results.

The [42-site check](blue-cacti/example.py) covers all 111,930 deletions of four vertices, the supporting facets and the 75-cell mesh. The sum of the sixfold cell volumes is 703,944, and the minimum is 360. The order uses 74 shared triangular faces.

## Polygonal blocks, pentagonal requests and contraction

The [polygonal block checks](polygon-blocks/) include independent calculations of the seven-contact tables and 9,500 fan products. In the [81-vertex example](polygon-blocks/example.py) there are 153 positive cells and 152 consecutive shared faces. The sixfold volume is 974,595,217,280.

The [pentagonal reduction](pentagonal-reduction/) checks both operations on tables and the incidence reduction on all 443 four-connected triangulations of orders 6 through 13 generated by plantri. In [the 17-vertex example](pentagonal-reduction/family.py), 21,369 path prefixes exclude a specified pair in the starting cone. A legal exchange realizes that pair. This failure concerns only the starting cone.

For [contracted stars](contracted-stars/), an independent [coloring check](contracted-stars/audit.py) covers 327,680 assignments for each diagonal. The [spatial check](contracted-stars/solid.py) constructs all ten orders on the same 416 cells. The restricted lower bound assumes that the specified interfaces survive.

## Gluing and removing a prescribed cell

The [gluing replay](pentagonal-gluing/) compares path matching with a second implementation based on coloring sites. It checks all sixteen rows of the exposure table, 122,500 pairs at opposite red sites and the 781,684 triangular-opening products involving two strips. An independent calculation recovers the 10, 16 and 20 choices for the binary family. For the sharp 18-vertex example the original cone and all fifteen meshes one flip away fail a prescribed pair. Two flips suffice.

The [five tree checks](five-trees/) verify 250 orders of fan additions. The [integer hull](five-trees/tube.py) has fourteen facets. Each of the 64 triangulations at the fixed apex gives fifteen cells and sixfold volume 1,832.

The [retention checks](one-retained/) use two coordinate constructions at each of three sizes. For 137 vertices the two realizations have 1,727 and 1,875 minimizing meshes with the specified cell retained. In the second realization the [walk omitting the cell](one-retained/erase.py) has 297 cells. These are conditions on one exit face. All of the examples have a traversal with free ends.

## Five-sided openings and the visibility test

The [forest extension](forest-extensions/) census regenerated 150,484 instances across eight parameter choices. They include repetitions. Every instance passed all twenty direct requests. Section 8 of the paper proves why those cases suffice for the bound of nine ordinary triangles, independent of the number of quadrangles. The [checker for the first lost request](forest-extensions/example.py) verifies both a flip and a change of diagonal on a true quadrilateral facet in two different realizations. Independent review included the bounded reduction, a separate small enumeration and the coloring and geometry checks.

For [quadrangular regions](square-forests/), two implementations reproduce the strip and center counts, including the change of center for the four exceptional products. [Pentagonal insertions](pentagonal-insertions/) uses a separate recurrence. It recovered 1,921 minimal sector tables and verified all 152 transitions of the 81-vertex example.

The [adjacent end-face checker](adjacent-rim/check.py) enumerated 21 fillings of the eight-sided patch and 49 of the ten-sided patch. None works at the specified corner. It also checked the surrounding traversals. The obstruction applies to a visit with fixed ends.

The [local filling checker](visibility/patches.py) tests Lemma 2.2 independently of its flip proof. It enumerates fillings with the given boundary and compares all marked passages with the local test. The 239 cases include 162 with coplanarities. The [verification notes](visibility/README.md#independent-check-of-the-local-filling-test) explain how signed minors cover the labelled five- and six-site configurations.

The [visibility searches](visibility/) use different tests for compatible cells and different constructions of the viewpoint regions. They agree on all 25 length rows, all maximum weights and the exact maximizing lists for each of two 14-site solids. For axial distances 5 and 3, the numbers of ordered lists in the chosen sector were 226,312,825 and 265,575,242. Candidates need not extend to a mesh, which is safe for an upper bound. The [first check](visibility/example.py) and [second check](visibility/repairs.py) verify that all four and all sixteen equality lists, respectively, do extend.

For the second solid, the [fixed-mesh check](visibility/repairs.py) tested 212 orders against 2,192 side patterns and 204 orders against 1,748 patterns. A separate audit by rational elimination gave the same minima of two and four backward steps. The printed frequencies include the eight orders with minimum nine in the second mesh. The [deformation check](visibility/limit.py) tests polynomial signs on the entire interval for the first solid. Lean verifies finite statements on the input coordinates, flip eligibility and selected orders. The general theorems and the exclusions over all views remain outside Lean.

## Review and limits

Separate Codex contexts reviewed fixed copies of the arguments and computations. The authoring and review contexts shared the project. This is internal review. The final checks reran the documented programs with assertions enabled on copies of the release inputs. They used integer or rational predicates for the geometric certificates. Where a construction varies coordinates to obtain an example, the resulting points are fixed before checking its mesh.

The [Lean 4 index](lean/README.md) distinguishes the verified geometry and combinatorics from the written proofs. No end-to-end formal proof of the unrestricted problem or of this whole collection is claimed. The [literature review](literature.md) reports the comparison with earlier results.
