# Cone duals and the moment-curve subfamily

## Opposite faces of an edge star

[Lean source](../opposite-stars/OppositeStars.lean) · [Exact scope and replay](../opposite-stars/README.md) · [Preprint](../opposite-stars.pdf)

Two triangles can meet the same rim edge, one at each pole of the star. The formal proof checks the local diagonal choice, a distinctness test on four cells, the counting bound on the tree of pieces and an abstract bound for the number of flips. The geometry, the dissection hypothesis, the passage through the pieces and the construction of the infinite family are proved in the article. The five reported declarations used only propositional extensionality and quotient soundness, or no axioms.

## Forest colorings, insertions and visibility

These five files use Lean 4.19.0 and its standard library. All 23 dependency reports contain at most propositional extensionality, classical choice and quotient soundness. None adds a problem-specific axiom.

* [ForestExtensions.lean](../forest-extensions/ForestExtensions.lean) checks the bounded parameter cases, two numerical estimates, the approximation of five boundary colors and the obstruction to one direct request on the eleven-triangle example.
* [PentagonalInsertions.lean](../pentagonal-insertions/PentagonalInsertions.lean) checks the request count, two table identities and two distance estimates.
* [AdjacentLadders.lean](../adjacent-rim/AdjacentLadders.lean) verifies the ordered traversal of the two odd ladders for arbitrary lengths, given their abstract graph.
* [ViewShelling.lean](../visibility/ViewShelling.lean) verifies seven statements for one 22-cell order. These include the directions of the shared faces, the shelling incidences, the sum of the absolute determinants and 231 separating forms.
* [InnerAxes.lean](../visibility/InnerAxes.lean) verifies five statements with no axiom dependencies on the second 14-site solid. It covers all 1,001 four-site determinants, the barycentric sign obstruction to a strict flip at small weights, and the weights and steps of the 23-cell and 25-cell orders.

The interpretation of these calculations as geometric meshes, the two large enumerations and the general theorems are outside these files. The [quadrangular regions paper](../square-forests.pdf) has separate exact computations and no Lean claim.

## Pentagonal gluing and the cost of changing ends

The following Lean 4.19.0 checks use only the standard library.

* [Recenter.lean](../pentagonal-gluing/Recenter.lean) proves the new center works given the [ring and path incidences](../pentagonal-gluing/RECENTER.md). [BinaryLeaf.lean](../pentagonal-gluing/BinaryLeaf.lean) checks the obstruction with at most one missed cell and the relevant determinant signs in the 18-vertex example. Together the two files give 17 dependency reports.
* [FiveTrees.lean](../five-trees/FiveTrees.lean) gives ten reports on local angle labels, edge counts, the final contraction bound and parity at opposite sectors.
* [RankCost.lean](../one-retained/RankCost.lean) gives eight reports for the local transitions and counting inequalities in the retention theorem.

None of these files adds problem-specific axioms. The geometric decompositions, transfer from meshes to the records, and verification of arbitrary gluings remain written arguments.

## Three local calculations

* [PolygonCuts.lean](../polygon-blocks/PolygonCuts.lean) proves five statements about the choice of a diagonal, the effect of reversing an order and the count at a site with five incident edges.
* [PentagonalTransfer.lean](../pentagonal-reduction/PentagonalTransfer.lean) gives eight dependency reports for the finite transfer rule, including the criterion for arbitrary sequences of extensions. See the [scope](../pentagonal-reduction/LEAN.md).
* [ContractedStars.lean](../contracted-stars/ContractedStars.lean) gives six reports for the eight-column obstruction and the selection with two misses. See the [scope](../contracted-stars/LEAN.md).

The Lean 4.19.0 replays use no added axioms. The geometric realizations, the interpretation of the cuts and the larger table searches remain outside these formal statements.

## Triangles beyond two layers

[TriangleOrders.lean](../blue-cacti/TriangleOrders.lean) proves five finite statements by kernel computation in Lean 4.19.0 with zero trust. The statements verify orders of visits, incidences and boundary triangles in the two alignment cases and the five-sector construction. All five dependency reports are axiom-free. The [companion instructions](../blue-cacti/) separate this part from the orientation search, the sign of determinants, the block decomposition and the proof for arbitrary chains.

## Forests and crossings

* [ForestPeriod.lean](../blue-forests/ForestPeriod.lean) checks the repeated strips. [ForestContexts.lean](../blue-forests/ForestContexts.lean), [ForestWide.lean](../blue-forests/ForestWide.lean) and [ForestMix.lean](../blue-forests/ForestMix.lean) verify the stated matching implications for surrounding strips and branching. The [scope and replay instructions](../blue-forests/LEAN.md) separate those implications from the geometry, extraction of the tree, simultaneous orientation calculation and opening cases. There are 32 dependency reports.
* [BentLayers.lean](../bent-layers/BentLayers.lean) proves the displacement and load inequalities from component records with the stated parities. [Puncture.lean](../bent-layers/Puncture.lean) checks the two paths in the punctured disk. Extracting the records from the graph, the cap and sphere constructions and the geometric argument are in the paper. There are 11 dependency reports.

Both checks use Lean 4.19.0 with zero trust. Their reported dependencies are contained in `propext`, `Classical.choice` and `Quot.sound`. They have no proof holes or additional axioms.

## Three layers and changing centers

* [DeeperLayers.lean](../deeper-layers/DeeperLayers.lean) checks the 17 records, the 866 triangle products and induction over expressions assembled by the verified rules. A result for a patch supplying one of the records applies when that input is available. [Protected.lean](../deeper-layers/Protected.lean) checks two identities allowing longer repeated sequences. The 21 dependency reports contain at most `propext` and `Quot.sound`. See the [separate scope statement](../deeper-layers/VERIFICATION.md) for the computations outside Lean, including the geometric case analysis and the 290 representative words.
* [ChangingCenters.lean](../changing-centers/ChangingCenters.lean) checks 148 local witnesses and proves the positive inclusions for all 11,914 admissible inputs to the central quadrangle rule. One theorem allows uncapped natural widths. Its [five dependency reports](../changing-centers/LEAN.md) use at most `propext`, `Classical.choice` and `Quot.sound`. The calculation when the opening removes the center, the incidence argument and the geometric assembly are outside this file.

Both developments use Lean 4.19.0 at zero trust. Neither includes an unproved problem-specific axiom or an admission.

## Two layers from a center

[RadiusTwo.lean](../radius-two/RadiusTwo.lean) checks an induction over all finite expressions for patches with four or five contacts. At width at least two a four-sided patch admits all six choices of two ends, and both noncrossing ways to pair all four ends. The proof gives a derivation for each request. A different request may use different local moves.

The [formal guide](../radius-two/formal.md) explains the 22 records for five-sided patches and the 410 checked local transition rows. The file uses the Lean 4.19.0 standard library and zero trust. The ten printed dependency reports use only `propext` and `Quot.sound` or no axioms. There are no problem-specific axioms or proof omissions.

The [paper](../radius-two.pdf) proves how an actual boundary leads to these expressions, why the moves give positive tetrahedra, which face a cycle uses at a flat junction and how a tree of pieces can be joined. These geometric and structural results remain written proofs.

## Wedges, joins and the cost of insertion

Each of the following [checks](../verification.md) uses Lean 4.19.0, zero trust and warnings as errors. The declared dependencies include at most `propext`, `Quot.sound` and `Classical.choice`. The geometric hypotheses and their application to the polytope are written proofs.

* In [mixed wedges](../mixed-wedges/) the three files prove counting inequalities, substitutions of disjoint cell lists, the triangular corner orders and a finite exclusion. The exclusion checks possible orders on four lists of cells. The proof that the lists exhaust the fillings with the specified boundary uses a separate exact computation.
* [PairedSeams.lean](../paired-seams/PairedSeams.lean) verifies seventeen constructions including the common triangles, the outer contacts and the coverage. The eleven printed axiom checks report no dependencies. [SeamLower.lean](../paired-seams/SeamLower.lean) checks the search for short flip sequences subject to the specified prohibitions. The manuscript proves when the geometric data give those prohibitions.
* [FourConnectedLoss.lean](../four-connected-loss/FourConnectedLoss.lean) proves local statements about the eight-cell patch and the columns of the construction. It also proves the arithmetic bounds used to count losses. The spatial separation, the lower bound over all target meshes and the construction of the rational coordinates use the arguments in the paper.

## Two interior edges per cell and two insertion problems

The three files below use Lean 4.19.0 and its standard library. The linked directories give exact commands with zero trust and warnings treated as errors.

* [WindowPaths.lean](../window-meshes/WindowPaths.lean) constructs the two lists of vertices for the boundary paths in recursive expressions, verifies the edges they use and shows that the lists cover the vertices with no repetition. It also handles the exceptional chains. The [validity condition](../window-meshes/) excludes an impossible attachment. The paper proves why the geometric cases satisfy it.
* [CapTurns.lean](../cap-turns/CapTurns.lean) checks local composition tables and upper bounds on the available turns in three specified disks. All 26 declarations report no axioms. The [two searches for the first failures](../cap-turns/coloring.md) run outside Lean.
* [BranchingEdges.lean](../branching-edges/BranchingEdges.lean) verifies the thirteen path replacements, including the interfaces and the number of lost cells at each step. It also proves the arithmetic implications of the counting inequalities. The [construction](../branching-edges/) and the existence of the geometric separations used in the counts have written proofs.

The first and third files report no axioms or only `propext` and `Quot.sound`. The checks do not assert a theorem about all convex three-polytopes.

## Counting cells in the cactus construction

[CactusMesh.lean](../cactus-meshes/CactusMesh.lean) encodes the local cell counts for two kinds of passages, their substitution into sectors, the cycle around an interior edge and attachment across a triangular section. The five theorems bound the cost of every finite derivation, including the saving for a replaced sector. On $n$ vertices the two main bounds are $2n-8$ for the prescribed passage and $2n-7$ for the final assembly.

The [replay](../cactus-meshes/README.md) uses Lean 4.19.0 with trust zero. The reports list only `propext` and `Quot.sound`. The [paper](../cactus-meshes.pdf) supplies the geometric proof that the required operations exist and correspond to these records. The [polygon patch results](../fan-patches.pdf) are written proofs with separate finite checks.

## Closing paths on a rim

The [five- and seven-site proofs](../paired-cycles/lean/) use Lean 4.19.0 and the standard library. The ternary sign data include zero determinants. Given the five-set rule and a nonzero word, [WeakCycles.lean](../paired-cycles/lean/WeakCycles.lean) proves existence of a signed list of cells and a cyclic order with all prescribed contacts. The check includes every face, forbids the pole edge and requires each cell to have a strict sign. The binary proof on five sites even allows arbitrary binary assignments.

[WeakCatalogue.lean](../paired-cycles/lean/WeakCatalogue.lean) gives two families of 21 signed rotations covering the nonflat heptagon words. [WeakLower.lean](../paired-cycles/lean/WeakLower.lean) uses strict integer examples to show that fewer cannot suffice among these 28 prescribed rotations. The paper proves uniqueness of the two minimum choices. This bound is specific to that family of tests.

From `paired-cycles/lean/` run `python3 -B check.py`. The clean replay checks both generators, builds all 18 modules with zero trust and treats warnings as errors. Each of the 23 theorem reports lists no axioms. The determinant rule, interpretation as an exact filling, full classification and induction are in the [paper](../paired-cycles.pdf).

For a linear fan, [VerticalSpan.lean](../vertical-span/VerticalSpan.lean) verifies the discrete link minimum, weighted decision recurrence and lower bounds for repeated patterns. The [instructions](../vertical-span/) distinguish standard Lean dependencies from the geometric and deletion arguments in the article. The [prescribed vertex insertion](../prescribed-exits.pdf) has no Lean proof here.

## Exterior paths and their contacts

[Signed incidence and packing proofs](../exterior-paths/lean/README.md) · [The example](../exterior-paths.pdf) · [Diagram](../guide.md#how-many-exterior-paths-can-we-keep)

A fixed eight-vertex core has six prescribed pairs of triangular faces. Each exterior group needs two contacts unless it contains an end of the walk. The groups together need at least ten. The formal proofs give two ways to bound the available total by nine. One uses cancellation of signed faces. The other uses disjoint tetrahedron interiors and nine rational test points. This excludes even walks allowed to take extra steps between any two core cells. The proof for uncontracted groups states the outside adjacency restrictions explicitly. It allows repeated visits to a group.

The example tests also check an order after each single omission. The geometry connecting these hypotheses to a mesh, the surrounding fourteen-vertex construction and the complete classification of pairings use the paper and its exact programs. The Lean proofs concern the indicated core and specified contacts.

## Selecting sides from the coordinates

[Statements, limits and replay](angular/README.md) · [Spatial selection](angular/src/OpeningSelection.lean) · [Counts](angular/src/OpeningCount.lean) · [Three-turn paper](../three-turns.pdf)

The spatial theorems start from real coordinates, supporting planes, a triangular opening, a triangulated far surface and local incidence labels. They prove angular restrictions on the blocked sides, transfer them to the finite tables and obtain witnesses for a selection. A strict crossing on a plain side gives a geometric exchange. In the other branches a witness can identify an alignment or an expanded side requiring another argument. The finite implications do not assert that every set of branch hypotheses is realizable. The [scope notes](angular/README.md#remaining-inputs-and-limits) describe the degree filter and three cases in which the earlier ring or expansion argument applies.

## From a marked cycle to an actual mesh

[Construction](geometry/MarkedFlipConstruction.lean) · [Geometric example](geometry/MarkedFlipTriangularAssembly.lean) · [Paper, Lemma 6.1](../blocked-triangles.pdf#page=15) · [What is still open](../guide.md#what-would-settle-the-problem)

In real three-space, let a vertex $p$ lie strictly beyond a triangular facet $abc$ and strictly beneath all other facets of a convex polytope $Q$. Suppose a closed walk of neighboring boundary triangles starts and ends at $abc$, crosses $ac$ first and $bc$ last, and visits every other triangle on the walk just once. It may miss triangles. Each missed triangle must share a side with a visited one, with the two projected diagonals crossing strictly inside each segment. This is the **cycle hypothesis**. Finding such a walk is a separate problem.

**What the theorem checks.** The theorem `PolytopeGeometry.MarkedFlip.traversal_with_allocation` returns a mesh of the enlarged hull and a Hamiltonian path whose end faces are $pac$ and $pbc$. It also proves both triangles are exposed facets. A cell has four affinely independent vertices. Together the cells cover the hull. Every pair intersects in the convex hull of its common vertices and consecutive cells share three vertices. The vertices remain extreme and every one occurs. The inputs include the halfspaces of the hull, its original vertex set, the supported triangles covering the far surface with face-to-face intersections, and the side incidences and cycle above. The theorem does not assume an output mesh, a Hamiltonian path or disjoint choices of neighbors.

The [allocation](geometry/MarkedFlipEval.lean) assigns each omission a different host on the walk. Each such pair of old cells is replaced by three cells at a strict piercing or two at a flat boundary diagonal. The proof allows both kinds together. The [local order](geometry/MarkedFlipBlocks.lean) and [region equalities](geometry/MarkedFlipRegion.lean) specify exactly which cells change and where their replacements occur in the path. Every retained old cell has an interval of length one. The number of new cells is the old count plus the number of three-cell replacements.

**Two examples.** In the [triangular case](geometry/MarkedFlipTriangularAssembly.lean) one omitted triangle goes to the fourth visit and all six output positions are checked. In the [mixed case](geometry/MarkedFlipBlocksCheck.lean) a strict and a flat replacement meet along an interface, giving five cells from four. The examples have separate [integer](geometry/triangular_check.py) and [rational](geometry/mixed_check.py) tests.

From this directory, with the geometry project's pinned Lean 4.19.0 and mathlib dependencies, the final target imports all 37 new geometry modules. The independent build compiled those modules individually with warnings treated as errors. The 96 printed reports used only `propext`, `Classical.choice` and `Quot.sound`.

~~~sh
(
    set -e
    cd geometry
    lake build MarkedFlipTriangularAssembly
    python3 -B triangular_check.py
    python3 -B mixed_check.py
)
~~~

## Choosing a common set of changes

[Three pairs of end faces](../three-turns.pdf) · [Data and tests](../three-turns/)

For each side that cannot be used, assign the failure to an endpoint. An endpoint on the rim takes none. At an interior site under the hypotheses of the charge test, at most two spokes can be assigned there and two must be consecutive. The paper proves these geometric restrictions. The Lean proof uses them as explicit hypotheses about an arbitrary assignment. It asks whether every possible selection could contain an unavailable side.

* [ThreeTurnCharges](ThreeTurnCharges.lean) proves the inference, and [ThreeTurnChargeCatalogue](ThreeTurnChargeCatalogue.lean) applies it to 2,375 selections at the 84 remaining original openings. For each admissible assignment **one selection works for all three turns**. The assignment may affect the choice.
* [InteriorCharges](InteriorCharges.lean) proves the inference used at an opening in a strip. [InteriorCatalogue](InteriorCatalogue.lean) checks the 350 primary tables and four further cases. Two cases also use an extreme-point hypothesis. In each qualifying set at least three sites receive at most one charge. Lean derives the numerical inequality and verifies the two incidence lists. [InteriorIndividual](InteriorIndividual.lean) checks the six single-turn conflicts.

These files verify the finite implications on encoded data. Reading triangle incidences from rotations, deriving the angle and extreme-point bounds, checking the cycle words and lifting them to arbitrary odd lengths are separate parts of the argument. The code below regenerates each checked table, compares its bytes and runs Lean at trust level zero. All 95 reports in the first group and 374 in the second were empty. The larger table takes longer to check.

~~~sh
(
    set -e
    out=$(mktemp -d)
    python3 -B replay_charges.py ../three-turns > "$out/ThreeTurnChargeCatalogue.lean"
    python3 -B replay_interior.py ../three-turns > "$out/InteriorCatalogue.lean"
    python3 -B replay_individual.py ../three-turns > "$out/InteriorIndividual.lean"
    for name in ThreeTurnChargeCatalogue InteriorCatalogue InteriorIndividual; do
        cmp "$name.lean" "$out/$name.lean"
    done
    for name in ThreeTurnCharges ThreeTurnChargeCatalogue InteriorCharges InteriorIndividual InteriorCatalogue; do
        LEAN_PATH="$out" lean -t0 -j1 -s 60000 -DwarningAsError=true "$name.lean" -o "$out/$name.olean"
    done
)
~~~

The separate [strip-closing file](../closing/StripClosing.lean) verifies eight local statements involving switch order, parity, simultaneous movements and bounds. Its [replay instructions](../closing/#replay) distinguish them from the sign invariant, complete constructions and geometry.

## Hexagonal layers

[Paper](../triangular-annuli.pdf) · [Exact checks](../annuli/) · [AnnularTrace](geometry/AnnularTrace.lean) · [Independent import](geometry/AnnularTraceCheck.lean)

The first calculation in the paper bounds how much the depths of nested pairs can increase in one layer. `AnnularTrace.local_bound` proves the inequality at a single gap from the four explicit cases of `Row`. The theorem `layer_bound` sums it over a permutation of a finite set, canceling terms at neighboring gaps. The second calculation tracks two counts, the number of regions of one parity and the number of vacancies on those regions. `endpoints_iff` characterizes when the numerical recurrence `Trace` can attain either terminal condition after **an even number of layers**. It proves necessity and constructs numerical traces in both feasible cases. The import checks the layer inequality and examples at widths five and six.

From `lean/geometry` run

```sh
lake build AnnularTrace AnnularTraceCheck
```

Both sources were checked directly with Lean 4.19.0 and the pinned Mathlib revision in [lakefile.toml](geometry/lakefile.toml), treating warnings as errors. The printed axioms are `propext`, `Classical.choice` and `Quot.sound`. The graph interpretation, construction of spanning paths, geometric insertion and general existence problem are outside this formal proof.

## Realization covers

[Paper](../realization-covers.pdf) · [Reproduction](../rigidity/README.md) · [RealizationCover](geometry/RealizationCover.lean) · [Independent import](geometry/RealizationCoverCheck.lean)

Suppose a family of sets covers all words of length $m$ over an alphabet of size $L$. Within each set and at each position, knowing the letter in at most one other position rules out some letter here. The other position may depend on the set and on the position being tested. If $L$ is positive and $2j\le m+1$, then the number $N$ of sets satisfies $L^j\le N(L-1)^j$. The largest allowed exponent is $\lceil m/2\rceil$.

`RealizationCover.Restricted` expresses that local condition. `slice_bound` proves the counting lemma for sets of words fixed off a finite set of positions. `cover_bound` proves the displayed inequality for arbitrary finite types of positions, letters and covering sets. The import test checks a two-letter parity cover, rejects the unrestricted set of words and applies the bound to a single position. From `lean/geometry` run

```sh
lake build RealizationCover RealizationCoverCheck
```

Both modules were also checked directly with Lean 4.19.0 and the Mathlib revision in [lakefile.toml](geometry/lakefile.toml), treating warnings as errors. The printed axioms are `propext`, `Classical.choice` and `Quot.sound`. The reduction of a mesh to the local restrictions, the geometry, the decision-tree corollary and unrestricted TOPP 29 are outside this Lean proof.

## Radial interfaces

[Paper](../radial-interfaces.pdf) · [Reproduction and inputs](../interfaces/README.md#lean-and-paper) · [InterfaceDisk](InterfaceDisk.lean) · [Independent import](InterfaceDiskCheck.lean)

The 23-site disk of Lemma 4.1 has 42 triangles including the opening and 37 tiles after five pairs are formed. In Lean 4.19.0, `InterfaceDisk.no_turn` excludes a Boolean coloring that is mixed on every tile, connected in both classes in the original triangulation, true at 8 and false at 11 and 13. Connectivity uses monochromatic walks along triangle edges. A first-exit argument justifies each of the 107 cut clauses. The kernel checks the 985-node proof against all 184 clauses from [disk.json](../interfaces/disk.json) and the explicit lists in the module. [Paired36](Paired36.lean) supplies the generic soundness theorem and requires [its original input](../pairs/forced.json) for elaboration.

`positive_orders` checks four simple cyclic orders, their required turns and their visits to at least one triangle of each tile. Two orders realize the otherwise forbidden turn by releasing the extra side or by changing a diagonal in a flat pair. `InterfaceDiskCheck` imports both theorems and verifies failure of those two orders under the original restrictions. The obstruction uses only `propext`, `Classical.choice` and `Quot.sound`. The finite order and label checks are axiom-free. The geometry, the equivalence with marked mesh existence, NP-completeness, the general loss bounds and unrestricted TOPP 29 are outside this Lean proof.

## Corner assignments

[Preprint](../corner-assignments.pdf) · [Computational checks](../corners/) · [Lean source](geometry/CornerAssignment.lean)

In Theorem 1.2 the three corners of a prescribed triangle are reserved. The module gives the finite matching proof on the remaining triangles. The input `Data` specifies their three sides each, a maximum of two owners per side, the three boundary sides with one absent from the remaining triangles, corner slots with different labels at consecutive incidences, and the planar edge bound after putting back the three reserved sites. It does not assume Hall's inequality.

* `side_count` counts sides meeting an arbitrary family once or more and twice.
* `supported` identifies the two corresponding sets of sites seeing at least one or two labels. `capacity` proves the cut bound using planar sparsity.
* `padded_hall` proves Hall's condition including arbitrary subsets of auxiliary requests. `choose` applies Mathlib's finite Hall theorem, using the size identity and a common finite palette of size at least two. It supplies a distinct slot per triangle and exactly two slots per site.

Use the pinned mathlib in the geometry project with Lean 4.19.0.

```sh
cd geometry
lake build CornerAssignment
```

The direct compiler run and a separate import check printed only `propext`, `Classical.choice` and `Quot.sound` for these five declarations. Deriving the finite hypotheses from a sphere embedding, constructing the bipolar orientation and circuit, the geometric operations, and the exact examples are outside this module. The paper proves the mathematical steps and the [independent replay](../corners/verify.py) checks the given coordinates and cell orders.

## Two exceptional adjacencies

[Preprint](../two-exceptions.pdf) · [Computational checks](../exceptions/)

[PairBalance.lean](PairBalance.lean) proves the signed coefficient calculation in Section 3. A free circuit is supplied with two lists of integer spoke weights and a flag recording whether it surrounds the digon. The function `orbit` combines orientations with the indicated signs and winding changes. Theorem `orbit_leading` computes the leading term for any weight obeying the midpoint identity. Theorems `common_sign` and `nonzero` give sign agreement and nonvanishing for a finite list of products with the pin data, circulation inequalities and arrow counts specified in the paper. The module also proves the disk identities, the numerical density bound, the sign change under reversal, the affine cancellation and the three-edge cut counts.

Run from this directory with Lean 4.19.0 and the standard library.

```sh
lean PairBalance.lean
```

The direct check and a separate import gave the same axiom reports for 15 declarations, using only `propext`, `Quot.sound` and in two cases `Classical.choice`. The module does not formalize the construction of a plane map's factor data, the topological winding argument, the bijections between orientations and matchings, the geometric insertion or the catalog. Those inputs and deductions are justified in writing or by the separate computations at the links above.

## Two triangles forming a cut

[Preprint](../fan-trees.pdf) · [Examples and checks](../fans/)

[HingedSection.lean](geometry/HingedSection.lean) uses the real [HamiltonianMesh](geometry/PolytopeGeometry.lean) predicate. For a vertex at the origin, a `Wing` records a triangle cut from the hull by the intersection of a plane with a closed halfspace. The two triangles use forms $L,R$ in opposite orders. Their planes can meet other parts of the mesh. The assumptions include the full half-plane cuts and a point of each triangle strictly on the appropriate side of the other plane. Noncollinear radial spokes give such a description in the paper.

- `keep_corner` uses barycentric coordinates and the intersection equality for cells. A point in a convex combination with a positive contribution from a corner cannot lie in a face missing that corner.
- `inside_of_point` shows that a cell meeting the open sector lies in its closure. `across` shows that a change of side must use a triangle of the cut. `same_side` proves that a path using both triangles has its endpoints on the same side.
- `third_impossible` rules out a third owner of a triangular face. A `Sector` has two designated faces with all remaining faces on supporting planes. At an internal visit `forced` proves that a designated face must be used. The theorem `PolytopeGeometry.HingedSection.endpoints` combines the forced steps and the cut result for two such retained cells.

[RetainedSection.lean](geometry/RetainedSection.lean) now proves `owner_unique_at` directly for two owners strictly on the same side of a plane. The previous full-section lemma follows with its original statement. From this directory, with Lean 4.19.0 and the pinned mathlib, run

```sh
cd geometry
lake build RetainedSection HingedSection
```

Direct compilation and a separate import reported only the standard Lean axioms for all 19 printed declarations of these two files. The formal proofs take the actual plane and mesh data as hypotheses. The projection establishing those data, the collinear case of the two-triangle argument, the local replacement orders, the global loss counts and the rational realizations are written proofs.

## Crossings in a disk

[Preprint](../disk-crossings.pdf) · [Exact computations](../crossings/)

[DiskCrossing.lean](DiskCrossing.lean) proves that a bounded family of intervals with the flagged joining rule misses an integer (`uncovered`). The arithmetic induction `repeatedBound` turns the one-occurrence estimate into a bound for any number of occurrences given the shortening rule. The embedded walks, existence of the switches and verification of these rules in the cover are proved on paper. The metric argument uses a discrete geodesic space with the tree four-point inequality and a depth function specified by two distant points. The results `depthDrop`, `balls` and `orbitStep` give the intersection and displacement inequalities for the next assigned representative, given the source distance bounds and target translations.

[PortGeometry.lean](PortGeometry.lean) uses integer homogeneous rows. It checks the determinants on the ten points, the supporting triples and corner lists, the degree constraints and the signed face and adjacency tests for the displayed cycle with five retained ports. The interpretation as a geometric filling, the topological arguments about the disk, the spanning construction and the complete census of meshes are outside these two modules.

Run from this directory with Lean 4.19.0 and its standard library.

```sh
lean -j 1 -s 40000 DiskCrossing.lean
lean -j 1 -s 40000 PortGeometry.lean
```

The direct checks and a separate import give identical axiom reports for the thirteen printed declarations. No declaration in these reports uses axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

## Polygonal facets and retained sections

[Preprint](../polygonal-stars.pdf) · [Mesh certificates and exact replay](../attachments/)

- [RetainedSection.lean](geometry/RetainedSection.lean) uses the real [HamiltonianMesh](geometry/PolytopeGeometry.lean) and extreme vertex set. Its section data specify three on-plane vertices, no others on the plane, the planar slice contained in the triangle, and vertices in both open halfspaces. The mesh must contain the triangle as a face. The module proves that no cell straddles the section. A Radon partition rules out two different owners on one side. The theorems `endpoints` and `no_cycle` prove that the first and last cells are on different sides and that, for at least three cells, these ends cannot be adjacent. No other section is assumed retained.
- [AttachmentHeights.lean](geometry/AttachmentHeights.lean) verifies the real-coordinate strict crossing inequality and the comparison of two affine functions at consecutive gaps. It assumes the orientation signs of the indicated convex corners. The selection of gaps and the replacement of the cells remain geometric arguments in the paper.
- [AttachmentIncidence.lean](AttachmentIncidence.lean) starts from the integer homogeneous rows of Example 5.4 and the two-tip example in Section 8. A `Pattern` records presence of cells and selected faces. Every specified wall must have an owner on the inside. At an interior face of a present cell there must be a cell on the other side, and two different cells cannot lie on the same side of a common face. Exterior faces are selected precisely at contacts, treating absent ones as unselected. On a present cell exactly two faces must be selected. Equivalently each triple of its four faces has one or two selections. A nonempty block spending both incidences at every cell on internal faces and returns inside the block cannot coexist with another required return outside. These conditions follow from any legal circuit. The theorems `star_impossible` and `fourMarks_impossible` exclude the single return and the double return in Example 5.4. The theorem `twoTips_impossible` excludes the six-contact prescription on the equal-height input. The interpretation of a geometric filling as this relaxation is on paper.

From this directory with Lean 4.19.0 and the pinned mathlib, run

```sh
lean -j 1 -s 40000 AttachmentIncidence.lean
cd geometry
lake build AttachmentHeights RetainedSection
```

The direct and downstream checks of the 15 printed declarations use only standard Lean axioms. The exact loss formula, the simultaneous replacements and the full question are outside this formalization.

## Four-cycle cuts and the choice of an apex

[Preprint](../four-cycle-cuts.pdf) · [Programs, repair certificates and exact example](../quadrangles/)

Three modules address two parts of the proof.

- [AngularCharges.lean](geometry/AngularCharges.lean) uses positive real sector angles measured in half-turns. In a cyclic list of at least five sectors with sum at most two, at most two consecutive pairs can each have sum at least one. If there are two, their spoke indices are consecutive.
- [RepairChoices.lean](geometry/RepairChoices.lean) derives the constraints on charging failed sides to their ends. Given the cyclic angle data, an order on spokes, eligible vertices and a certificate branching on failed omissions, `AngularCharges.choose_repairs` yields a witness for which every omission has a side passing both strict angle tests.
- [BoundarySearch.lean](geometry/BoundarySearch.lean) proves the branch rule for changing the cone vertex. `PolytopeGeometry.BoundarySearch.mesh_of_plan` concludes existence of a [HamiltonianMesh](geometry/PolytopeGeometry.lean) in real three-space. Its inputs are the extreme vertex set, a finite halfspace description, the triangulated boundary with its supports, incidence and connectivity of the diagonals within facets, a deletion budget respected by these diagonals, and the decision tree. The paths in the tree are orders of surface triangles. Coverage of the whole solid, full-dimensional tetrahedra, pairwise intersections, distinctness and all steps of the dual path follow using [SurfaceCone.lean](geometry/SurfaceCone.lean).

With Lean 4.19.0 and the pinned mathlib, run from this directory

```sh
cd geometry
lake build RepairChoices BoundarySearch
lake env lean -j 1 -s 40000 -DwarningAsError=true CheckQuadrangles.lean
```

[CheckQuadrangles.lean](geometry/CheckQuadrangles.lean) imports the modules and prints the axiom dependencies of all 20 results. They were checked both directly and after import with the locally built pinned modules. Their dependencies are confined to `propext`, `Classical.choice` and `Quot.sound`. This verifies the stated implications. The geometric construction of the sector data, the topological reduction, the production and completeness of the finite inputs, and the unrestricted statement remain outside this formalization.

## Parallel paths and marked insertion

[Preprint](../parallel-passages.pdf) · [Exact checks](../slits/)

The main geometric statement verified here is [Proposition 6.4](geometry/MeshInsertion.lean). Given a host traversal and a traversal through a second convex hull, `PolytopeGeometry.insertion_mesh` proves that splicing the second list in place of one tetrahedron gives a [HamiltonianMesh](geometry/PolytopeGeometry.lean) on the full hull. The two hulls must cover the desired solid and overlap exactly in the old tetrahedron. Each face shared with a retained cell has a linear support on the second vertex set with strict inequality elsewhere. The new list has to own the specified entrance and exit faces at the correct ends. Empty contacts and one-cell lists are allowed. The proof derives all intersections across the join, distinctness, coverage and the path order.

Two additional files use only Lean 4.19.0 and its standard library.

- [SlitPotential.lean](SlitPotential.lean) proves existence of shortest walks and the largest normalized potential from reachability and nonnegativity of closed walks, the current bounds, triangular sums and equality on all tight predecessors of an optimal face.
- [SlitOrder.lean](SlitOrder.lean) proves the index permutation and the adjacencies after the two-step joins for every slit length. It proves the parity criterion for regular assignments along a strip and classifies the two possible exceptions at the bottom.

From this directory, with Lean 4.19.0 and the pinned mathlib dependencies in `geometry`, run

```sh
out=$(mktemp -d)
for m in SlitPotential SlitOrder
do
  lean -j 1 -s 40000 -DwarningAsError=true -o "$out/$m.olean" "$m.lean" || exit 1
done
(
  cd geometry || exit 1
  lake build MeshInsertion || exit 1
  lake env lean -j 1 -s 40000 -DwarningAsError=true MeshInsertion.lean
)
```

All 26 reported declarations were checked directly and again from an importing file. The axiom lists are subsets of `propext`, `Classical.choice` and `Quot.sound`. The replay used the pinned sources with a local build of the required mathlib modules. The file checks do not construct the two input meshes from the combinatorial hypotheses. Planarity, the slit, the linked paths, the geometric star and ladder changes, the verification of support hypotheses at a cut, and Theorem 1.1 remain written proofs. The [finite certificates](../slits/) use separate programs.

## Triangle transversals

[Paper](../triangle-transversals.pdf) · [Programs and exact meshes](../triangle-edges/)

The following modules build with Lean 4.19.0 and the standard library.

- [PeelParity.lean](PeelParity.lean) proves that switching on a sequence of even edge sets, each exposing at most three previously uncovered edges, yields a spanning selection with unchanged cut parities.
- [CutDemand.lean](CutDemand.lean) obtains a connected selection for any list of paired parity demands. It proves the transfer to one or two ignored edges, controlling the two possible odd endpoints.
- [DiskOrder.lean](DiskOrder.lean) takes edge labels, their primal endpoints in deletion order and the closed incidence walks of the interior vertices in the weak dual. It derives the switching hypotheses and proves `all_pairs` and `trail_parity`. Connectedness here means that every nonconstant binary cut has a selected crossing.
- [TriangleBounds.lean](TriangleBounds.lean) checks the inequalities used in the two counting arguments and proves correctness of the coloring rule for all outside colors of a diamond.

From this directory run

```sh
export LEAN_PATH="$(mktemp -d)"
for f in PeelParity CutDemand DiskOrder TriangleBounds
do
  lean -j 1 -s 40000 -DwarningAsError=true -o "$LEAN_PATH/$f.olean" "$f.lean" || exit 1
done
printf '%s\n' 'import DiskOrder' 'import TriangleBounds' \
  '#print axioms DiskOrder.all_pairs' '#print axioms DiskOrder.trail_parity' \
  '#print axioms TriangleBounds.diamond' > "$LEAN_PATH/Check.lean"
lean -j 1 -s 40000 -DwarningAsError=true "$LEAN_PATH/Check.lean"
unset LEAN_PATH
```

[SurfaceCone.lean](geometry/SurfaceCone.lean) proves the real-coordinate coning step. Its input `HullRows` is a finite half-space description of the convex hull. The `SupportedPath` input gives nondegenerate triangles on supporting planes missing the apex, their coverage of the opposite surface, their proper intersections and an edge-adjacent order. The supporting planes may differ. From these data `cone_supported_path` proves [HamiltonianMesh](geometry/PolytopeGeometry.lean) on the full hull. The proof derives a supporting row hit by each ray, covers the solid, verifies affine span, proves intersections equal the convex hulls of common vertices, and checks distinctness and three shared vertices per step. The plane-span lemma in [PolytopeCone.lean](geometry/PolytopeCone.lean) is now public so the two coning theorems share its proof.

Use the [geometry subproject](geometry/lakefile.toml) with its pinned mathlib revision. From this directory run

```sh
(cd geometry && lake build SurfaceCone)
```

For the recorded checks we used the same Lean and mathlib versions via `LEAN_PATH`, made fresh local builds and reimported the compiled modules. Axiom reports for the 27 graph and arithmetic declarations and the five new real-coordinate declarations use at most `propext`, `Classical.choice` and `Quot.sound`. The geometric data and incidence and degree conditions are hypotheses of the transfer lemmas. Selecting the apex, constructing those data from the triangle bound, realizing polygon passages and proving the full section replacement remain written arguments. None of these files proves `UniversalExistence`.

## Two prescribed turns

[Paper](../two-turns.pdf) · [Graph and mesh checks](../turns/)

[TurnSigns.lean](TurnSigns.lean) proves the integer density bounds, face counts in the disk on the left of a path, parity and sign invariance for the assignments, and noncancellation for arbitrary lists of reversal orbits satisfying the displayed numerical conditions. The proof uses the coefficient formula in [HexDirection.lean](HexDirection.lean). It includes the opposite-offset check explaining the restriction in the sign table.

[TurnSurgery.lean](TurnSurgery.lean) checks compatibility of the three cut choices when each side excludes at most one, parity under shortening an odd arc, and the counts, positions and substitutions for the hexagon. The simultaneous opposite chords are included. [TurnCheck.lean](TurnCheck.lean) imports both modules, checks the expected statements and proves that the unrepaired contact choice in that case fails its bound.

[TurnSplice.lean](TurnSplice.lean) proves injectivity, surjectivity and all adjacencies after replacing an arbitrary slot of a spanning path. The theorem `cone_splice` takes a path through triangular bases and proves the result for the cones using [ConeBridge.lean](ConeBridge.lean). It uses intersection in exactly three vertices for cell adjacency and includes the end slots. Its inputs specify that the bases miss the tip, the new cells are fresh, and the incident old neighbors meet the new ends in the indicated contacts.

Run with Lean 4.19.0 in this directory. The output directory should be empty initially.

```sh
export LEAN_PATH="$(mktemp -d)"
for f in HexDirection ConeBridge TurnSigns TurnSurgery TurnCheck TurnSplice
do
  lean -s 40000 -j 1 -DwarningAsError=true -o "$LEAN_PATH/$f.olean" "$f.lean" || exit 1
done
printf '%s\n' 'import TurnCheck' 'import TurnSplice' \
  '#print axioms TurnSigns.noncancellation' '#print axioms TurnSurgery.all_turns' \
  '#print axioms TurnSplice.cone_splice' > "$LEAN_PATH/Acceptance.lean"
lean -s 40000 -j 1 -DwarningAsError=true "$LEAN_PATH/Acceptance.lean"
```

The reported dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`. The plane graph arguments supplying the numerical data, the determinant interpretation and the geometric partition into tetrahedra remain written proofs. The files do not formalize the full graph theorem or the unrestricted existence problem.

## Lifting heights and vertex transversals

[PanelFlow.lean](PanelFlow.lean) proves the existence of a cut crossing from a positive edge under the two propagation implications and a strictly increasing coordinate. It proves the counting inequalities for ordered lists of ranks and lists of mixed disks, the endpoint arithmetic and the three-slot estimate at five marks. The graph traversal is stated for abstract vertices with natural number order indices.

[HeightVariation.lean](geometry/HeightVariation.lean) proves a linear algebra lemma over the reals. If an allowed substitution can be detected by a common annihilator at every row, and no substitution can strictly enlarge the row span, then the original rows are independent. Adding a vector detected by the annihilator gives the dimension contradiction for a square system. The ratio formulation, cross-multiplied support comparison, bracket inequalities and a planar sector comparison are included.

From this directory with Lean 4.19.0 and the [pinned mathlib](geometry/lakefile.toml) available, run

```sh
lean -s 40000 -j 1 PanelFlow.lean
(cd geometry && lake env lean -s 40000 -j 1 HeightVariation.lean)
```

The recorded audit used Lean 4.19.0 and the same mathlib revision via `LEAN_PATH`. Direct compilation and downstream imports each checked 13 and 6 axiom reports, respectively. The only dependencies listed are drawn from `propext`, `Classical.choice` and `Quot.sound`. Neither file uses a placeholder or any problem-specific axiom. The conversion of geometry to ordered ranks and propagation, simultaneous genericity, the regular splice, the three-exit argument and the connection to the [integer example](../lifts/) are written or computational checks. See the [paper](../affine-lifts.pdf) for precise hypotheses.

## Opposite edges of hexagons

[Paired36.lean](Paired36.lean) reads [forced.json](../pairs/forced.json). It checks the graph and label data, proves soundness of a finite search-tree checker and proves that every connected spanning two-factor hitting the four displayed pairs contains edge 18, the dual edge between nodes 9 and 10. Connectedness means meeting every proper nonempty cut. Eight explicit cuts suffice for the checked proof. The file also checks the two positive orders before splitting and three after splitting by adjacency and coverage.

From this directory, using Lean 4.19.0 without mathlib, run

```sh
lean -s 40000 -j 1 Paired36.lean
```

All ten axiom reports were checked both directly and by importing a fresh compiled module. The finite decisions use kernel reduction. The proof uses at most `propext` and `Quot.sound`, with no placeholders, native decision procedure or problem-specific axioms. The identification of the input files with the manuscript tables, total cycle counts, general complexity results, realization, substitutions and tetrahedralization arguments remain outside this Lean check. The [companion audit](../pairs/) gives the independent finite checks.

## Gluing along a two-factor

The [paper](../collars.pdf) gives proofs of the geometric statements and the graph construction. Three Lean 4.19.0 modules check parts of those proofs and the associated finite data using Lean's kernel. From this directory run

```sh
lean -s 40000 -j 1 PortSwitches.lean
lean -s 40000 -j 1 CollarDisk.lean
lean -s 40000 -j 1 Fragment38.lean
```

- [PortSwitches.lean](PortSwitches.lean) proves necessity of connectivity of the union of alternatives and sufficiency under the even-cut hypothesis. It works for arbitrary lists of quadruples, including repeated labels. It does not assume that an appropriate two-factor of the given polytope has been found.
- [CollarDisk.lean](CollarDisk.lean) checks 23 oriented triangles, directed edge cancellation, projected area data, strict support at height 8, the precise coplanarity at height 9, three orders on the 20 triangles missing the apex, and three orders on all 23 faces. These are the local orders in Proposition 4.4 and Corollary 5.7.
- [Fragment38.lean](Fragment38.lean) constructs the dual edge table from the triangles of the [fragment data](../collars/fragment.json) and proves that no selection meets every proper cut and has degree two everywhere. The degree and cut constraints imply a finite clause system. The soundness proof reduces a refutation to ordinary case splits on edge selections. A kernel check certifies the refutation tree and verifies the incidence and cut tables. The [generator](../collars/fragment.py) and JSON reader provide data to check, with no assumption of correctness of the proposed proof tree.

The 22 named declarations were checked both from source and after import of the compiled modules. The axiom reports contain at most `propext`, `Classical.choice` and `Quot.sound`. The orientation and coverage lemmas, the derivation of the two-layer graph, the spanning tree argument, the transfer to arbitrary retained cones, and the general existence problem are outside this formalization. See [mesh verification](../collars/README.md) for independent integer checks.

## Reconstruction from prescribed cells

[BoundaryCompletion.lean](geometry/BoundaryCompletion.lean) proves propagation across intersecting lists in a connected graph of lists. For real coefficients with integral local differences it proves the common shifts, uniqueness with a zero at each minimum, and integrality. The geometric derivation of the incidence lists and equations and the existence of those zeros are written proofs in [Sections 2 and 3](../reconstruction.pdf). [InteriorBounds.lean](InteriorBounds.lean) checks the bound on distinct labels in four-sets ordered by intersection and the final inequalities for paths and cycles. It does not prove geometric connectedness or the pentagon count.

Use Lean 4.19.0 and the mathlib revision in [geometry/lakefile.toml](geometry/lakefile.toml). From this directory run

```sh
lean -s 40000 InteriorBounds.lean
(cd geometry && lake env lean -s 40000 BoundaryCompletion.lean)
```

Both files built and were imported from their compiled modules. The nine axiom reports use subsets of `propext`, `Quot.sound` and `Classical.choice`. The [exact program checks](../interior/) are separate.

## Edge subdivisions and sparse graphs

[LadderContacts](LadderContacts.lean) proves that every marked position and turn, at arbitrary strip length, has both alternatives of one of the ten exterior tests in the abstract contact model. [LadderStrategy](LadderStrategy.lean) proves by induction that a decision tree works for every outside matching and every simultaneous choice of local offers. [SparseExtension](SparseExtension.lean) verifies extension of two induced forests in a graph with at most `2n−2` edges on each nonempty set of `n` vertices, given a precolored set of `r` vertices inducing at least `2r−3` edges. It includes the case of a nonconstant coloring of a triangle. All three files built and were imported together in Lean 4.19.0. Thirteen axiom reports use only standard Lean axioms or none. The geometry behind the contact rules, the edge separation theorem, the four-sided disk argument and evaluation of the [catalogue](../ladders/) are outside the formal proofs.

## Hexagons and heptagons

[HexDirection](HexDirection.lean) proves the integer sign and leading coefficient calculations for the boundary prescription. [HexPairs](HexPairs.lean) handles noncrossing matching and imbalance lemmas. [SevenRim](SevenRim.lean) excludes a spanning order with black excess one given the three white neighborhoods in the obstruction. The translation from the embedded disks, the graph inputs and the geometric deductions are written proofs. [Paper](../hexagonal-cycles.pdf) · [Reproduction commands and exact scope](../hexagon/)

## Small boundary disks

[RimTree](RimTree.lean) proves the word induction for trivalent nodes and the final matching tests. [RimSharp](RimSharp.lean) proves the correctness of path enumeration by permutations, computes the first two lists of boundary pairs and excludes every pair of endpoints in the six-marker graph. The expanded nodes have a separate finite certificate. [Preprint](../rim-paths.pdf) · [Replay instructions and scope](../dominated/)

## A triangulated inner polygon

[PolygonSelection](PolygonSelection.lean) verifies the induction on arbitrary ordered polygon decompositions and all comparisons for the 79-row invariant. [Preprint](../inner-polygon.pdf) · [Independent checks, build commands and scope](../polygon/)

## Pendant cycles

[RimLadders](RimLadders.lean) verifies the arbitrary-length two-row traversal, including coverage, uniqueness and the endpoint computations. [RimAngles](geometry/RimAngles.lean) proves the planar coordinate tests and supporting-line inequalities. [Preprint](../pendant-cycles.pdf) · [Build commands and scope](../pendant/)

## Vertex insertion

[FanLoss](FanLoss.lean) proves the four-region obstruction and the cost inequalities for path duals. [FanTransfer](FanTransfer.lean) checks the signed boundary transitions, their telescoping sum and the count for arbitrary even fan lengths. The geometric interpretation remains a written proof. [Paper](../fan-insertion.pdf) · [Scope and commands](../insertion/)

## Repairing a punctured traversal

[ThreeStarTemplates](ThreeStarTemplates.lean) checks 16 signed replacements and the cyclic charge assignments. [ThreeStarGeometry](geometry/ThreeStarGeometry.lean) verifies real determinant comparisons. [ThreeStarBase](ThreeStarBase.lean) proves completeness of the path search for the encoded relation. [ThreeStarCensus](ThreeStarCensus.lean) assembles the four exact filling counts, both impossibility results and all three lower bounds. [Paper](../punctured-traversals.pdf) · [Build commands, scope and independent checks](../punctures/)

## Two interior sites and insertion

[NeighborRoutes](NeighborRoutes.lean) checks 908 path systems. [NeighborExclusion](NeighborExclusion.lean) computes the two supports, full cone orders, 18-list census and three exclusions, importing [StarRoutes](StarRoutes.lean). [SectorExtension](SectorExtension.lean) checks the order and endpoint counts for arbitrary lengths. [NeighborGeometry](geometry/NeighborGeometry.lean) proves the sign alternatives and real-coordinate inequalities. [Paper](../neighboring-stars.pdf) · [Build commands, scope and independent checks](../neighbors/)

## Pentagonal passages and five-connected spheres

[PentagonPatch.lean](PentagonPatch.lean) reads [the 41-triangle disk](../pentagons/patch.json) and checks the 51 path systems, coverage of the five cyclic spoke choices, degree data and numerical consequences of the component count and the path-partition inequalities. Use Lean 4.19.0 from here with `-s 40000`. The [paper](../five-connected.pdf) gives the geometric and topological arguments. [Construction and independent integer example check](../pentagons/)

## Paths through an edge star

[StarSpine.lean](StarSpine.lean) proves the two universal arc bounds in the rooted-tree word model. [StarRoutes.lean](StarRoutes.lean) proves soundness and completeness for its path recursion and checks the exceptional hexagon and seven-port obstruction. [StarGeometry.lean](geometry/StarGeometry.lean) gives four real-coordinate lemmas on ears and projections. The transfer between the geometric and discrete models is a written proof in the [paper](../star-routing.pdf). [Commands, input checks and limits](../stars/)

## Four contacts with coplanarities

[FlatSigns.lean](FlatSigns.lean) checks the sign deductions and positive orders in the [four-contact classification](../four-passages.pdf), including the 214 polygonal replacements. [FlatExclusion.lean](FlatExclusion.lean) checks the seven restricted censuses and the resulting augmented dual tests. Use Lean 4.19.0 with `-s 40000` from here. [FourContactGeometry.lean](geometry/FourContactGeometry.lean) uses the pinned mathlib revision for the real-coordinate separation, feasibility and determinant lemmas. [Replay and limits](../flat/)

A new direct compilation of `FlatExclusion.lean` and a separate import finished on 17 December 2026 under Lean 4.19.0. The source SHA-256 was `3afea2ef265001bb3d42318601481d25d0c24a03de6612b8344fd90f61eeb6da` and the [kernel input](../flat/kernel.txt) SHA-256 was `32c1dee09209e9616b79b379ff7f4076b22c1938fdfe2a5e01478de6d3daa55e`. The imported declaration `FlatWindows.inputs` reported no axioms. Each of `FlatWindows.excludeQ` through `FlatWindows.excludeW` reported only `propext`. This covers the seven restricted censuses, with the geometric reductions still outside that file.

## Gluing along triangular sections

[SectionRouting.lean](SectionRouting.lean) reads the [21 positive rows](../sections/routes.txt) and checks the labels, signed incidence and traversal conditions, the symmetry reduction and the supporting-plane tests on the maximal exceptional example. [SectionExclusion.lean](SectionExclusion.lean) computes the 85-filling census and the degree and connectivity checks for the four prescribed exterior arcs. Run both from here with Lean 4.19.0 and `-s 40000`. The implications from signs to geometry, completeness argument for the recursion and gluing theorem are proved in the [paper](../section-routing.pdf). [Scope and replay](../sections/)

## Cycle covers with coplanarities

[SectorCharges.lean](SectorCharges.lean) checks the four-sector local bounds, the alternatives at the two other corners of an interior triangle, and the numerical reserves used in the [cycle-cover theorem](../cycle-covers.pdf). [CoversNine.lean](CoversNine.lean) computes the supporting facets of the nine-vertex example and verifies the failed coloring tests at all apices, signed face incidences, volumes and the ten-cell cycle. Run with Lean 4.19.0 and `-s 40000`. The proof of the global construction, the interpretation of the geometric checks and the parity factor argument remain in the paper. [Independent replay](../covers/)

## The 157-tetrahedron cycle on the 84-vertex realization

Run `lean Cycle84.lean` from this directory with Lean 4.19.0. At elaboration the file reads the [published cycle](../gluing/cycle.json) into a closed Lean list. It serializes that list back to the original spelling and compares all 2,728 bytes, including the trailing line feed. The input's SHA-256 is `83b70434a73db735e7c134b6dcca7fbb29ed49379cce195d2c64ebfaf4134ef2`.

The kernel checks the following three properties of the elaborated list by reduction and a list induction. It has exactly 157 entries, each a strictly increasing list of four labels below 84. Every tetrahedron occurs once. Each consecutive pair, including the wrap from last to first, shares exactly three vertices. The length and label theorem and the cyclic adjacency theorem have empty axiom audits. The distinctness proof uses `propext` and `Quot.sound`. The separate [exact integer verifier](../hard-search/verify.py) establishes that these tetrahedra have the listed geometric incidences and cover the supplied hull. The file read and byte round-trip bind the Lean object to the artifact at compilation time. The kernel propositions concern the concrete list embedded by the elaborator.

## A formal bridge for pulling certificates

Run `lean ConeBridge.lean` with Lean 4.19.0. Let a family of base cells be specified by its vertex memberships, and take an apex outside every base cell. The cone over each cell adds precisely that apex to its vertex set. For every pair of distinct cell indices, `cone_face_iff_base_edge` proves that their cones have exactly three common vertices if and only if their bases have exactly two. Consequently `spanning_order_iff` proves that the very same ordering is a Hamiltonian path on one side if and only if it is one on the other. Both audits report only `propext`, `Classical.choice`, and `Quot.sound`.

For base triangles of a geometric simplicial complex, two shared vertices give a shared edge. For their full-dimensional cone tetrahedra in a geometric simplicial complex, three shared vertices give a shared triangular face. This is the interface to a pulling certificate. The Lean code establishes the incidence and order equivalences for arbitrary input families. The geometric construction must separately supply the base triangles, identify the apex, and establish that the cones form a tetrahedralization.

## The moment-curve subfamily

For every integer $N\ge3$ and every strictly increasing sequence of real numbers $t_0,\ldots,t_N$, let $p_j=(t_j,t_j^2,t_j^3)$. The convex hull admits a vertex-only tetrahedralization whose entire face-adjacency dual is a path. Its tetrahedra in path order are

$$
[ p_0,p_j,p_{j+1},p_N ],\qquad 1\le j\le N-2.
$$

### Geometric argument

Every listed point is a vertex because the affine functional $y-2t_jx+t_j^2$ is zero at $p_j$ and strictly positive at all the other samples. A plane restricts to a polynomial of degree at most three on the curve. Four distinct samples cannot lie on a common plane, since then its nonzero affine equation would restrict to a polynomial with four distinct roots. Thus the hull is full-dimensional, and each facet is triangular. Three distinct samples are noncollinear by their projections to the parabola.

For a triangle with indices $0<a<b<c\le N$, choose the plane functional whose restriction to the curve equals
$(t-t_a)(t-t_b)(t-t_c)$. Expanding gives an affine functional in $x,y,z$. Its value at $p_0$ is strictly negative, so the triangle is a facet exactly when every sampled value is nonpositive. The intervals of strict positivity are $(t_a,t_b)$ and $(t_c,\infty)$. Both contain no sample exactly when $b=a+1$ and $c=N$. This proves that the triangles opposite $p_0$ in the displayed tetrahedra are precisely all the facets avoiding $p_0$.

Coning $p_0$ to these facets covers the hull. Indeed, a ray from $p_0$ through an interior point reaches a unique last hull point on at least one facet. No facet plane through $p_0$ can contain that last point, because it would then also contain the interior point. The closed union of the cones consequently contains the closure of the interior, which is the hull. On a ray that meets a facet avoiding $p_0$, the intersection with that facet is the last point of the hull on the ray, by its supporting plane. Therefore the intersection of two cones is the cone on the common face of their base facets together with the apex. The cones form a face-to-face tetrahedralization. Two distinct tetrahedra share $p_0,p_N$, and have a third common vertex exactly when their indices differ by one. This proves the stated path claim, including the single-tetrahedron case $N=3$.

### Lean 4 scope

Run from this directory with the toolchain pinned in `lean-toolchain`:

```sh
lean MomentCurve.lean
```

The file depends only on the Lean standard library. For integer samples $t_j=j$, `supporting_triples` proves the nonpositive-side classification for every strictly increasing positive root triple in range. Set $m=N-2$. For the explicitly defined tetrahedron vertex sets, `four_distinct` proves the four labels are strictly ordered, `face_iff_consecutive` proves the exact equivalence between sharing three distinct vertex labels and having consecutive indices, and `dual_path` proves the existence of a bijective Hamiltonian ordering for arbitrary $m$. Each printed theorem uses only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

The connection between the cubic and the supporting plane, the convex-hull and coning arguments, and the extension to arbitrary real parameter samples are proved above in prose. The formal theorems concern the polynomial sign and explicit combinatorial complex. General convex 3-polytopes remain outside this subfamily. This artifact supplies an explicit verification example without a novelty claim.


## Counting endpoints of a path cover

Run `lean PathCover.lean`. The theorem `PathCover.endpoint_bound` proves that if each of k pairwise disjoint regions contains an endpoint of one of p nonempty paths, then k ≤ 2p. It allows the two endpoints of a singleton path to coincide. The [fragment argument](../gluing/family.md) proves that the required endpoints exist for the pulling duals in this family. Lean checks the counting implication using only `propext`, `Classical.choice` and `Quot.sound`.

## Two exact failures of local degree-four restoration

Run `lean DegreeFour.lean`. For the two cell lists in [the local obstruction](../degree4/), the kernel checks that cells use four distinct labels and proves nonexistence of any permutation in which every consecutive pair shares a face. The general search specification is proved in both directions. The label check has no axioms; the specification and the two negative theorems use only `propext`, `Classical.choice` and `Quot.sound`. Exact tiling geometry and the exhaustiveness of the two lists with the frozen cells are supplied by the separate integer-coordinate verifier.

## Transferring a cyclic order across one cell

Run `lean Specialization.lean`. The theorems `Specialization.open_at`, `Specialization.delete_one` and `Specialization.attach_one` construct a rotation of a spanning cycle, a spanning path after a specified vertex is deleted with survivor edges retained, and a spanning path after adding one adjacent vertex to a cycle. They use only `propext`, `Classical.choice` and `Quot.sound`. The [specialization theorem](../specialization/) supplies the geometric conditions under which the dual change has this form.

## Counting clusters served by a line

Run `lean LineCover.lean`. It constructs alternating matching edges in disjoint ordered path and cycle components and proves the bound of three vertices per available matching edge. For components of two vertices it proves the sharper factor two. It then checks the combination giving at most 15 clusters per line. The axioms reported are `propext` and `Quot.sound`. Component decomposition, geometric separation estimates and the exclusion of five independent secants are justified in the [geometric proof](../transversals/clusters.md).


## Rejoining the six endpoints exposed by a flip

Run `lean FlipCover.lean`. The theorem `FlipCover.successiveJoins` proves that when six endpoint slots belong to components of capacity two, two slots on the first side can join different components and two on the other side still join different components after that merge. It uses only `propext`, `Classical.choice`, and `Quot.sound`. The tetrahedral correspondence, other local cases, and full [flip inequality](../factors/flip-distance.md) are proved in prose.

## Choosing a rim triangulation with prescribed contacts

Run `lean BipyramidPorts.lean`. The theorem `BipyramidPorts.gridRoute` constructs a monotone unit-step grid walk avoiding a forbidden antichain or meeting exactly one forbidden node along two consecutive collinear steps, for the rectangle sizes in the [prescribed-facet proof](../descent/prescribed-bipyramid.md). The axiom audit reports only `propext`, `Classical.choice` and `Quot.sound`. Showing that the geometry produces an antichain, filling the local cavity, and lifting the path are proved in prose and checked on the finite coordinate fixtures.


## Hamiltonian placing orders on 84 vertices

Run `lean Placing84.lean` here. On the [two placing certificates](../hard-search/placing.md), nine kernel-checked theorems verify both permutations, valid labeled cells and counts, distinctness, all consecutive adjacencies and monotone birth stages for the 266-cell certificate. The two distinctness conclusions use `propext` and `Quot.sound`. The other seven report no axioms. The file additionally replays both placing constructions by executable integer determinant checks and compares the resulting cells and boundary facets. The geometric interpretation of placement and the completeness of the negative searches are proved separately in prose.


## A 14-vertex obstruction to chronological placing

Run `lean CapObstruction14.lean`. Six kernel theorems compute general position, the boundary and all last-vertex and penultimate-vertex cap data used in the [two-deletion proof](../hard-search/interval.md). The axiom reports are empty. The proof that these cap conditions exclude every chronological placing path and the larger two-ended search have separate mathematical and computational justifications.


## Extending the forest coloring for simple polytopes

Run `lean ForestColor.lean`. The theorem `ForestColor.cycle_free_coloring_extends` extends an acyclic red-blue coloring of an ordered prefix when each additional vertex has at most three earlier neighbors. It preserves prefix colors and excludes monochromatic simple cycles in a symmetric adjacency relation. The audit uses only `propext`, `Classical.choice` and `Quot.sound`. This proves the combinatorial coloring step of the [simple-polytope construction](../simple/). Its other combinatorial and geometric steps are proved in prose.

The same file proves `ForestColor.cycle_free_coloring_extends_with_shade` for a first added vertex of unrestricted degree whose assigned color occurs at most once among its earlier neighbors. The other added vertices obey the original three-neighbor bound. This proves the extension step of the [one-exception theorem](../simple/one-high.md), with the same Lean axiom report.


## Trimming a spanning trail

Run `lean TrailEnds.lean`. The theorem `TrailEnds.spanning_trail_with_unique_ends` extracts a contiguous spanning subwalk with distinct ends each occurring once, retaining adjacency and undirected edge simplicity, when at least two distinct vertices are required. The axiom audit reports `propext`, `Classical.choice` and `Quot.sound`. This is the endpoint-normalization step of the [exact common-apex criterion](../simple/trails.md).


## The regular 161-cell path

Run `lean TwoWeights84.lean` here. Seven axiom-free kernel theorems check both pole assignments, the switched cell pair, recovery of the 161-cell set, the path adjacency and strict lower support against every off-cell vertex for the two-height lift. The [geometric argument](../simple/sparse-weights.md) identifies the resulting regular tetrahedralization. The unbounded sparse-weight and two-owner obstructions are separate prose proofs.


## Three-owner counting

Run `lean ThreeOwners.lean`. It verifies the four-transition bound for compressed cyclic three-color words without an alternating pair of owners, and the arithmetic of the [patch and path-cover bounds](../simple/three-hit.md). The four audited theorems depend only on `propext` and `Quot.sound`. The star-complement lemma and the geometric construction have separate written proofs.


## The 175-cell two-pole path

Run `lean Interface84.lean` here with Lean 4.19.0. It imports the [saved path and poles](../simple/interface84.json) and [integer coordinates and facets](../hard-instance/polytope.json). The kernel verifies the 175 distinct nondegenerate cells, 174 steps sharing a triangle, uniqueness of the hitting pair even among arbitrary natural-number labels, and the two numerical thresholds on opposite sides of one. It proves their weak inequalities incompatible for a positive rational ratio. The audits use at most `propext`, `Classical.choice` and `Quot.sound`. The [written argument](../simple/interface84.md) supplies the real-height support inequalities, and the independent integer checker verifies mesh coverage and pairwise intersections. The membrane characterization and the universal question have no Lean proof in this artifact.

## Counting omitted triangular sections

Run `lean SectionCount.lean` with Lean 4.19.0. The seven audited results prove the vertex and edge count identities for the comparison sphere, aggregation of regional bounds, crossing parity and the conditional path and cycle cell bounds. They use only `propext` and `Quot.sound`. The geometric construction, lower bound theorem and its equality case are supplied in the [section argument](../descent/section-count.md). The arbitrary-rim minimum formula has a written proof and exhaustive numerical checks.

## Disk counts for triangle-free skeletons

Run `lean GirthDisk.lean` with Lean 4.19.0. The two disk theorems prove the bounds on surviving interior vertices and rim chords from the stated edge counts. A third theorem bounds the ordered face-size triples of positive curvature. The axiom audits report only `propext`, `Quot.sound`, and for the curvature proof `Classical.choice`. The [geometric proof](../simple/girth.md) supplies the incidence inequalities, coloring and Hamiltonian construction.

## Irrational planar incidences

Run `lean PerlesField.lean` with Lean 4.19.0. It derives the quadratic equation forced by the normalized Perles incidences and excludes rational solutions with arbitrary signed numerators and positive denominators. The normalized ring calculation has an empty axiom audit and the integer theorems use only `propext` and `Quot.sound`. The projective normalization, polytope construction, signed-circuit solver and Hamiltonian path verifications are supplied by the [written proof and exact checkers](../specialization/irrational/).

## Parity on the dual graph during vertex insertion

Run `lean CollapsibleFill.lean` under Lean 4.19. It proves the triangle base case, the two-link extension with actual connected spanning edge selections, and the resulting cone-over-a-tree parity theorem. The axiom audits list only `propext`, `Quot.sound` and `Classical.choice`. The use of these subgraphs in geometric insertion, the contraction of the old dual, and the distinction between a spanning trail and a Hamiltonian path are in the [written proof](../factors/collapsible.md).

## Four boundary contacts on a cactus of edge stars

Compile `CactusPorts.lean` with Lean 4.19. The finite tables decide which local pairings close a single cycle. `grammar_closure`, `ring_exists` and `marked_ring_exists` extend these choices to arbitrary patch depths, including a prescribed pair of contacts at a marked sector. The axiom audits report only `propext` and `Quot.sound`. The [identification of geometric meshes with this recursion and gluing across triangle sections](../factors/cactus.md) are written proofs.

[CapAbsorption.lean](CapAbsorption.lean) checks the strict and flat [cap splice](../descent/path-absorption.md) as abstract ordered cell sets with explicit contact relations, for arbitrary lengths. Geometric realization and global assembly are outside this check. Run `lean CapAbsorption.lean` from this directory.

[RunExpansion.lean](RunExpansion.lean) proves that substituting disjoint nonempty oriented chains for nodes of a spanning path preserves adjacency, endpoints, unique visits and coverage when the used contacts are retained. This is the abstract lifting step in the [four-edge chamber proof](../factors/rank4-cell.md).

## Real geometric statement and verified base case

[PolytopeGeometry.lean](geometry/PolytopeGeometry.lean) defines `UniversalExistence` for finite extreme vertex sets spanning real three-space. A mesh consists of nondegenerate four-vertex cells, equality of their union with the convex hull, equality of every solid intersection with the convex hull of the common labels, and three common vertices in consecutive cells. The ordering visits each cell once. `vertices_used` derives usage of every input vertex from extremality and coverage. `tetrahedral_input` proves the four-vertex case. `sector_cut` and `ray_cut` prove the closed-sector and exposed-triangle equalities in real barycentric coordinates used in [pendant-ring deletion](../descent/pendant-fan.md). The passage from a given geometric mesh to those coordinates and supporting planes is part of the written proof. `UniversalExistence` has no proof in this package.

[PolytopeBipyramid.lean](geometry/PolytopeBipyramid.lean) proves `triangular_bipyramid` in this same interface. For three base vertices and opposite poles whose segment crosses their closed triangle, it proves the two nondegenerate tetrahedra cover the hull, intersect in the base and give a Hamiltonian mesh. The hypotheses specify the plane, crossing and nondegeneracy, with no assumed tiling or path. This includes every convex triangular bipyramid in real three-space.

[PolytopeCone.lean](geometry/PolytopeCone.lean) proves `cone_planar_path`: a face-to-face planar triangulation in edge-adjacent path order lifts to a `HamiltonianMesh` when coned to an apex off the plane. The proof derives coverage, face intersections and nondegeneracy of all tetrahedra. The planar path is a hypothesis. Its existence for every convex polygon is proved in the [written strip construction](../facet-path.md).

[TwoPlaneSection.lean](geometry/TwoPlaneSection.lean) proves the two-plane section formula for real convex hulls and its nested-section consequence, as used in [the two-plane construction](../two-planes.md). It does not formalize the subsequent facet-dual traversal.

[DoubleConePath.lean](geometry/DoubleConePath.lean) proves `doubleCone_planar_path` for a supplied planar triangle path and two poles on opposite sides whose segment meets the closed base. Its Hamiltonian mesh traverses all upper tetrahedra in base order and all lower tetrahedra in reverse, crossing their shared final triangle. The proof derives all solid intersections, coverage, nondegeneracy and the consecutive three-vertex contacts. The general lemma `opposite_cones_inter` identifies the common part of cones over two different flat bases. Constructing the planar path for an arbitrary polygon remains a written step.

This subproject uses Lean 4.19.0 and the mathlib revision pinned in its [Lake file](geometry/lakefile.toml). From `lean/geometry`, initialize its dependencies with `lake update`, obtain the compiled mathlib cache with `lake exe cache get`, and run `lake build`. To replay the printed axiom checks directly after that build, run `lake env lean PolytopeGeometry.lean` and the same command on `PolytopeBipyramid.lean`, `PolytopeCone.lean`, `TwoPlaneSection.lean` and `DoubleConePath.lean`. Each theorem prints its axioms. The replay used the pinned revision and only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

[FlatCycleCut.lean](FlatCycleCut.lean) proves the arbitrary-length three-crossing cut lemma for [specialization](../specialization/flat-collapse.md); the kernel reports `propext` and `Quot.sound`. Run `lean FlatCycleCut.lean` from this directory.

[CapLeg.lean](CapLeg.lean) proves the two-layer chain traversal used by the [cap linkage theorem](../degree4/cap-tree.md) for every positive length. Run `lean CapLeg.lean` with Lean 4.19.0. Its four axiom checks report only `propext` and `Quot.sound`.

[Prime27.lean](Prime27.lean) proves soundness of a face-deletion path check on a finite graph rotation. [prime27.py](prime27.py) regenerates 433 Lean declarations for the 126 pinned cyclically four-connected records at dual order 50. Each declaration uses kernel reduction with `by decide`. From the problem directory run `python3 lean/prime27.py /path/to/nonham50c4.pc > /tmp/Prime27Replay.lean`, then `lean -j 2 /tmp/Prime27Replay.lean` with Lean 4.19.0. The final axiom check reports only `propext`, `Classical.choice` and `Quot.sound`. The geometric conversion, catalogue completeness, cap placing and one-polygon safe-fan argument remain outside Lean.

[SmoothingPatch.lean](SmoothingPatch.lean) checks the adjacent and opposite contacts of the four-cell constructions and both prescribed pairings of the six-triangle boundary patch used at order 29. Run `lean SmoothingPatch.lean` with Lean 4.19. All five axiom lists are empty. This concerns the labeled finite patches.

## Joining the two cycles in a forest chamber

Run `lean ForestSwitch.lean` with Lean 4.19.0. For disjoint injective vertex orders, the [square-switch proof](ForestSwitch.lean) gives exact coverage, injectivity and an equivalence describing all directed cyclic adjacencies in their concatenation. The axiom audit uses only `propext`, `Quot.sound` and `Classical.choice`. The [geometric argument](../descent/inner-forest.md) supplies the two rows, the cross edges, the convex cuts and the gluing of tetrahedralizations.

## A degree-five insertion with a fixed exterior

With Lean 4.19.0 run `lean FrozenInsertion.lean`. The [finite certificate](FrozenInsertion.lean) verifies the affine arithmetic, exhaustive subset test and free-end path failure of all eight candidates. It also verifies the marked path attaining one omitted cell. The [geometric proof and coordinate constructor](../degree4/pentagon_search/chains.md) apply the finite obstruction to an arbitrary chain.

## Removing one vertex of the 84-point obstruction

Run `lean Deletion84.lean` under Lean 4.19.0. The [coordinate and incidence proof](Deletion84.lean) checks 162 strict supporting triangles after deleting vertex 6 and the exact 158-cell order at apex 30. The [written proof](../degree4/deletion84.md) links Euler saturation and convex coning to these checks.

[ClusterContraction.lean](ClusterContraction.lean) verifies the three-contact path-cover contraction used in the [two-round stacking identity](../gluing/two-stacking-rounds.md). It starts with the tagged path visits and their contact data.

## A puncture at a five-sector vertex

Run `lean PuncturedVisits.lean` and `lean ThreeStarRepair.lean` with Lean 4.19.0. The first checks unmarked connector pairings in the two-visit case. The second verifies the exact signed-coordinate flip and cell-order certificates for the 13-point fixture. The [proof and verification scope](../descent/punctured-threshold.md) distinguish these claims from the full local mesh census.

## Opposite tips of adjacent facets

The [geometry module](geometry/FacetNeighborFlip.lean) formalizes strict segment–triangle intersections using positive normalized real barycentric weights. It proves the two crossing sign tests for affine-independent data. Build `FacetNeighborFlip` in the pinned geometry project. The [application](../descent/facet-neighbor-flips.md) identifies the signs from the triangular supporting facets and lifts a path using the resulting flip.

## Parallel flips from a cone

Run `lean ConeFlipRound.lean` using Lean 4.19.0. The module proves that the three replacement cells of a forward flip admit at most one internal visit in an injective spanning order with the stated neighbor relations. It also proves that the pendant cell after a reverse flip occupies an endpoint. The [full one-round criterion](../factors/cone-flip-round.md) uses these lemmas together with geometric and graph arguments given in prose.

For the integer [351-vertex type](../factors/two-parallel-rounds.md), run the following from this `lean` directory with Lean 4.19.0. These modules load the two committed JSON files during elaboration.

```sh
lean ParallelRoundWitness.lean
lean ParallelRoundCrossings.lean
lean -j 1 -s 65536 ParallelRoundSupports.lean
```

The first module verifies the cone on the supplied boundary, both rounds of four disjoint replacements, and equality up to permutation between the final mesh and the duplicate-free 694-cell path. It checks all 693 triangular contacts. The second verifies that each of the eight tip pairs and seam triangles has positive barycentric weights with equal total mass and equal coordinate sums. The third module computes each listed triangle’s plane in integer arithmetic and checks strict support against every off-facet vertex. The all-apex lower bound uses the written projection proof and the exhaustive seed calculation. The implication from these geometric checks to a face-to-face subdivision of the convex hull, and the general existence conjecture, are outside these modules.

## Five-neighbor deletion

With Lean 4.19.0, run `lean SectionPeeling.lean`, `lean OctahedralCavity.lean`, `lean DeletionPorts.lean`, and `lean QuadrilateralDeletion.lean` in this directory. In the pinned mathlib project, compile [FiveNeighborClique.lean](geometry/FiveNeighborClique.lean) with `lake env lean FiveNeighborClique.lean`. It proves the shared-face count, the four-port capacity bound and the existence of a clique traversal with distinct selected owners. The core modules verify finite disk and cavity classifications and enumerate the spanning orders in the port graphs. The proof that a five-label filling exists, the identification of the geometric gap and the survival of contacts are written arguments. [Vertex deletion](../descent/five-neighbor-deletion.md) · [Steiner-point removal](../descent/steiner-deletion.md)

Run `lean SteinerPairing.lean` to verify the fifteen possible perfect matchings when six contacts pass through two filling cells, three contacts per owner. The certificate constructs a spanning order for each matching. [Interior Steiner-point application](../descent/steiner-deletion.md)

## Matched bipyramid and flat bridge moves

With Lean 4.19.0, compile `CapLeg.lean` to a temporary directory and put that directory on `LEAN_PATH` before running `lean BipyramidPocket.lean`. The two pocket and central fan theorems construct an injective spanning walk from the local face-contact and disjointness conditions. The [matching proof](../factors/marked-prism.md) supplies the geometry and the other cases. In the geometry project run `lake env lean FlatBridgeConnectivity.lean` to check the abstract connectivity argument for splitting a degree-two vertex and joining the two sides of the replacement. The [bridge proof](../obstruction/polygonal-bridges.md) establishes planarity, geometric legality and the classification of the hulls.

Run `lean PrismMatchingParity.lean` with Lean 4.19.0 for the [expanded prism](../factors/expanded-prism.md). On every odd rim with nonempty edge-disjoint horizontal row selections, it supplies a column occupied on just one layer. Lifting the resulting boundary cycle to the polytope remains a written argument.

## Boundary path covers and the 283-vertex example

Run the following in this directory with Lean 4.19.0. The concrete witness module reads the adjacent JSON certificates during elaboration.

```sh
lean CornerPathCover.lean
lean TerminalDisk.lean
lean -j 1 TraceableCoverWitness.lean
```

The first module proves the marked-run identities and the averaging bound used in the [path-cover comparison](../factors/corner-cover.md). The second proves endpoint and color counts for the disk projection. The third checks the two labeled boundary paths on 128 and 562 facets, incidence and local obstruction data, the two-path cone at apex 69, and the closed dual order on the 523 tetrahedra. The general projection, the geometry of the cap construction in arbitrary realizations, and the parametric family are written proofs. The unrestricted existence question remains open.

Run `lean TraceableCoverOrientation.lean` in the same directory. Lean checks nonzero determinants of all 523 cells, oriented face cancellation, and agreement with the exact sixfold hull-volume sum computed from the 562 boundary triangles. Strict support of each facet against all remaining vertices is checked in Python. The [local port verification](../factors/seed-terminal-verification.md) gives the separate kernel replay for the terminal and transit disks, including the 19 finite refutations. The [one-flip construction](../factors/traceable-one-flip.md) has its own Python replay.

## Supporting planes and strict flips

In the pinned Lean 4.19 mathlib project, run `lake env lean SupportingExit.lean`, `lake env lean MaximumCornerCrossing.lean` and `lake env lean SharedPairMinors.lean` on the files under `geometry/`. The first proves the strict crossing from normalized neighboring supports. The second gives a maximizing-coordinate proof applicable to three neighbors. The third independently checks the determinant-sign alternative for the stacked octahedral disk. Hull incidences, aligned four-cell switches, the global path extension and parallel-flip count are written arguments. [Geometric proof](../descent/degree-three-exits.md) · [Fixed-port construction](../factors/octahedral-port-flip.md)

Run `lean OctahedralExitPaths.lean` in this directory to reconstruct all three local flips and check their thirteen-cell spanning paths and prescribed endpoint faces.

## Cone distances and regular repairs

From the pinned mathlib project run `lake env lean ../ConeDetour.lean`. The kernel checks the symmetric-difference identity, the lower bound for routes of single edge toggles through a prescribed mesh, the two-star cardinality calculation, the binary cyclic color bound, and the final region-count implication. The [geometric sweep](../simple/cone-geodesics.md) and [all-mesh detour bound](../simple/cone-detours.md) use additional written arguments.

From this Lean directory compile `lean -o OctahedralExitPaths.olean OctahedralExitPaths.lean` and run `LEAN_PATH=. lean OctahedralExitSubsets.lean`. The latter proves that existence of a prescribed local traversal is equivalent to the finite search predicate and certifies all seven nonempty flip subsets. The two-weight lifting calculation is verified separately in [exact arithmetic](../simple/two-weights283.md).

## Angular packing for marked vertices

Run `lake env lean OwnerMeridians.lean` in the pinned geometry project. The kernel proves strict chord intersection and its barycentric lift, the finite disjoint-interval budget, the narrow/wide count, the planar determinant identity in edge-aligned coordinates, and the final count implication. The convex meridian section, the geometric interpretation of disk transitions, strip area, construction of strictly convex panels and the recursive longest-path bound are written proofs. The exact vertex and facet checks are in the linked Python scripts. [Unbounded hitting number](../simple/unbounded-owners.md) · [Longest-path fraction](../simple/owner-shortness.md)

## Noncofacial vertices and prescribed pentagonal contacts

Use the pinned Lean 4.19.0 toolchain in this directory.

```sh
lean RadialSix.lean
lean StripRouting.lean
lean -s 30000 TwoCuts.lean
```

* [RadialSix](RadialSix.lean) proves the finite length, parity and chord alternatives for an excursion from a radial six-cycle, given the distance and incidence constraints in the [apex proof](../noncofacial.pdf). The planar separation and the replacements of paths across faces are written arguments.
* [StripRouting](StripRouting.lean) proves a ranking for the two-row return route of arbitrary positive length and two path impossibilities for the abstract adjacency data in the [aligned family](../pentagonal-strips.pdf). The necessary tags and restrictions are derived from the geometric fillings in the paper.
* [TwoCuts](TwoCuts.lean) checks the actual lists for Example 4.3 of the apex paper, cyclic adjacency, determinant data and equality of signed face chains. Its three audited theorems have empty axiom lists. The [integer checker](../routing/verify.py) separately checks supporting faces, intersections and failure of the original cone.

The remaining audited declarations use only subsets of `propext`, `Classical.choice` and `Quot.sound`. No problem-specific axiom or unfinished proof is used. These checks leave the general geometric theorems, graph partition result and enumeration to the written proofs. See the [reproduction notes](../routing/).

## Single-vertex and double-vertex deletion

From this directory with Lean 4.19.0 run

```sh
lean CapTree.lean
lean -s 40000 DoubleCap.lean
```

[CapTree](CapTree.lean) gives the structural proof that failure on the three child slots at a root is equivalent to the alternating forced pattern, for every finite rooted triangle tree. Its two audited theorems use `propext`, `Classical.choice` and `Quot.sound`. [DoubleCap](DoubleCap.lean) uses kernel reduction for 64 assignments in each of three quadrilateral configurations. The checks bind each path partition to explicit cells and contacts encoded as subsets of the six labels. They check coverage, distinctness, all face incidences, distinct terminal labels and the six outer bits. The three tables use only `propext`. The two-cell propagation step has an empty axiom audit. The files contain no unfinished proofs or additional axioms.

The correspondence with geometric deletions, the existence and completeness of the angular seams, the counting and coloring arguments, and the all-order degree and gluing theorems are written mathematics. The [exact programs](../joint/) check the examples independently. The global conclusion is a degree condition and does not require the selected graph to be connected.
