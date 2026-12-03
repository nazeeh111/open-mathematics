# Lean verification

From this directory, run `lean SlopeReduction.lean` with Lean 4.19.0.
The file uses only Lean's bundled `Std` library. Both displayed axiom
lists should contain `propext`, `Classical.choice`, and `Quot.sound`.

Each round doubles the graph and joins corresponding vertices whose degree
is below the target. After four rounds, a finite simple graph of maximum
degree at most four is an induced subgraph of a four-regular graph.
Restricting the vertex placement preserves both the allowed edge directions
and the exclusion of third vertices on edge interiors.

`fixedPalette_iff_regular` applies when all graphs must use the same palette.
`boundedSlopes_iff_regular` applies when each graph may choose its own palette
subject to a size bound. The coordinate formulation specializes to real
straight-line drawings, with edge crossings allowed. Both theorems establish
reductions. A numerical upper or lower bound requires a separate argument.

## Normalized pentagon search

Run `lean PentagonSearch.lean` with the same toolchain. The file evaluates
the exhaustive search for the seven-vertex graph obtained by adding a
matching on the four-vertex side of `K_{3,4}`. It fixes the endpoints of
one matching edge at `(0,0)` and `(1,0)` and considers the three common
neighbors in coefficient order, using their interchangeable labels.

All computations use integer coefficients in the basis `1, φ`.
`directionsHaveUnitDeterminants` checks the inverses used by the
intersection routine by kernel reduction. `normalizedSearchExhausted`
checks that every candidate fails the finite drawing tests using
`native_decide`, which relies on Lean’s compiler through `Lean.ofReduceBool`.
The geometric argument that
this candidate search covers real drawings, and the separate
classification of palettes drawing `K₅`, are outside these Lean files.

## Six-slope coordinate witness

The theorem `exactCoordinateWitness` in `PentagonSearch.lean` checks the
24 edges of the 12-vertex disjoint union against its explicit coordinates.
It verifies distinct vertices, use of all six directions, exactly one of
them per edge, and clear edge interiors across both components.

## Tree-partition coordinates and five-point patterns

With the same Lean 4.19.0 toolchain run `lean TreePalette.lean`, `lean TreeSeparation.lean` and `lean K5Patterns.lean`.

`TreePalette.lean` proves the denominator-cleared rational formulas for directions inside a bag and across a parent–child pair, positivity of the parent–child displacements and horizontal separation of consecutive depth layers. `TreeSeparation.lean` proves the digit-injectivity and integer separation of different equal-depth center heights. The passage to the rational vertical slope bound, the final exclusion of all blocking vertices and the cited tree-partition decomposition theorem are in the written proof.

`K5Patterns.lean` verifies the finite cyclic-pattern classification for four distinct omitted vertices. It uses kernel evaluation. The affine classification and the parametric drawing of the seven-vertex component are proved in the research note and checked by its Python verifiers. The commuting-generator bound has a written proof and executable exact examples. The universal degree-four question remains without a formal resolution.

## Projection of a grid into the plane

Run `lean PolynomialGrowth.lean` with the pinned toolchain. It proves the exponent encoding i+d·j is injective on the d-by-d range and a nonzero wedge coefficient survives that encoding. It also checks nonvanishing for a sufficiently large integer evaluation of a finite integer coefficient list. The common algebraic evaluation uses Eisenstein's criterion in the written proof. Neither the external grid embedding theorem nor the full growth characterization is formalized here.

## Expansion and frame distributions

Run `lean FrameExpansion.lean` using Lean 4.19. The integer-weight layer-count and finite coarea identities imply a weighted expansion inequality for small supports. The theorem `summed_expansion` sums it over frames with a common mass and bounded edge variation. The finite box distribution has rational weights, so the written argument can clear denominators for this step. The geometric frame formulas, approximate invariance and full log-log lower bound are established in prose.

## Parity covers and the four-direction projection

From this directory, use Lean 4.19.0 and a temporary build directory for the two local imports.

```sh
cover_build=$(mktemp -d)
lean -o "$cover_build/PolynomialGrowth.olean" PolynomialGrowth.lean
lean -o "$cover_build/ParityCover.olean" ParityCover.lean
LEAN_PATH="$cover_build" lean ParityProjection.lean
```

`ParityCover.lean` proves the matching boundary size and its behavior under symmetric differences. `ParityProjection.lean` verifies injectivity and the exact normal-coordinate test for the four basic integer directions and combines it with the boundary count. General real palettes use the domination inequality in the written proof.

`ApollonianRows.lean` uses Lean 4.19.0 and mathlib v4.19.0, commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. In a Lake project with that mathlib revision and the imported modules built, run `lake env lean /absolute/path/to/ApollonianRows.lean`. Its field theorem gives the two possible completions of three fixed rows under the Gram constraints in characteristic different from two. The relative-matrix theorem recovers equality or a single Descartes reflection. The cover assembly, group expansion input, girth argument and passage to all base graphs are in the written proof. The original slope-number dichotomy remains open.

## Matching and two-terminal assembly

With the same pinned mathlib environment as `ApollonianRows.lean`, run `lake env lean /absolute/path/to/TwoPort.lean` and `lake env lean /absolute/path/to/CliqueFlow.lean`. Both use Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

`TwoPort.lean` verifies the translation and scale aligning the two terminal lines, the common scaling of child displacements, and affine segment-parameter preservation. `CliqueFlow.lean` verifies the circulation port identities, within-clique displacements and the finite linear-form avoidance lemma. The global generic choice, graph decomposition, matching argument and the 8- and 14-slope conclusions have written proofs. Neither these formal checks nor the rational examples settle the unbounded component-size case.

## Sharp six-terminal prism

In the same pinned mathlib environment run `lake env lean /absolute/path/to/TriangularPrism.lean`. The kernel checks degree three at each vertex, the prescribed-direction rigidity equivalence, its determinant interpretation, and absence of collinear reference triples. The reported axioms are propext, Classical.choice and Quot.sound or a subset. The general stress bound and the permutation-chain redraw have written proofs.

## Connected five-palette pin

Lean 4.19.0 and its bundled standard library suffice. Compile the existing PentagonSearch module into a temporary import directory, then run the punctured and rational checks from this directory.

```sh
build=$(mktemp -d)
lean -o "$build/PentagonSearch.olean" PentagonSearch.lean
LEAN_PATH="$build" lean PuncturedPentagon.lean
lean RationalPuncturedJoin.lean
```

PuncturedPentagon checks the complete normalized enumeration for the seven-vertex graph with only one extra matching edge. It includes the nonincident-point tests for both final vertices. RationalPuncturedJoin checks the positive twelve-vertex quartic witness, its graph and all segment incidences. The five-point classification, reduction to the normalized search, and the theorem for arbitrary connected graphs with a spare incidence have written proofs.

## Parameter transfer

In the same pinned mathlib 4.19.0 environment as TriangularPrism, run `lake env lean /absolute/path/to/PaletteTransfer.lean`. The file proves the signed-width identities, parallel-connector transmission and the equation forced by closing the chain. The proper realizations, degree over Q(φ), determinant bounds and the unlabeled rational redraw are established in the written arguments. The full boundedness question remains open.

## Cyclic directions and the bipartite example

Using the same pinned mathlib 4.19.0 environment, run `lake env lean /absolute/path/to/CyclicDirections.lean`. The file checks the even and odd index classes, sums modulo 2m, and the composition of two odd reflections. Its finite computations check the octagon labels for K₄,₄ and the shared decagon palette. HarmonicCrownWall checks the normalized t=0 anchor case; it does not cover the other 19 exceptional values or the open intervals. The convex-hull and Fourier proofs and the full harmonic crown exclusion are described in [the proof and exact replay](../bipartite-palettes.md).

## Eleven-vertex certificate

Run `python3 palette/eleven_lean.py` from the problem folder with Lean 4.19.0 on PATH. The driver supplies the generated graph and coordinate records to ElevenCoordinates. Lean checked all 3,853 placements, reporting propext, Lean.ofReduceBool and Quot.sound. The reduction and catalogue coverage are in the [minimum-order proof](../eleven-vertices.md).

For order twelve the same coordinate predicate takes the order and expected record count as generated inputs. Run `python3 palette/eleven_lean.py --order 12` from the problem folder. The expected count is 21,207. As at order eleven, native evaluation checks the placements and Python generates the graph catalogue.

## Clique-removal fibers

With the pinned Lean 4.19.0 compiler run `lean CliqueFibers.lean` from this directory. The file checks the budget bound for the two specified operations and proves that a triangle cannot cross a matching cut. The graph reconstruction and drawing arguments are in the [K₄-free reduction](../clique-free.md).

## Regularization without four-cliques

Using Lean 4.19.0, compile SlopeReduction into a temporary import directory and check K4Regular there as in the PuncturedPentagon replay. K4Regular proves that every triangle in a double lies in one copy, that doubling preserves K₄-freeness and that the same slope-count bound applies before and after reduction to quartic inputs within this class. The separate edge-connectivity completion criterion has a written cut proof.

[GeneralPositionSplits.lean](GeneralPositionSplits.lean) verifies local recovery of the shape parameter from four spokes, including vertical spokes and the nonincident-vertex obstruction. Replay with Lean and mathlib v4.19.0 as specified in the file header. The movement bound and general-position constructions are proved in the [research note](../general-position-splits.md).

[FourPortGluing.lean](FourPortGluing.lean) verifies the intersection and subfield calculations for [four-port affine assembly](../port-gluing.md), including the exceptional parallel join. The transcendence count and graph construction are proved in the research note. Replay with Lean and mathlib v4.19.0 as specified in the source header.

[ThirteenCoordinates.lean](ThirteenCoordinates.lean) checks integer placements of the 31 connected triangle-free quartic graphs on 13 vertices. Run `python3 palette/thirteen_triangle_free_lean.py` from the problem folder with Lean 4.19.0. Each generated coordinate theorem is proved by kernel reduction. See the [coverage proof](../thirteen-triangle-free.md) for the Python enumeration and its scope.

[StrandSweep.lean](StrandSweep.lean) checks threshold crossings for strictly increasing rank paths and their sums. Run `lean StrandSweep.lean` with Lean 4.19.0 and Std. The [drawing argument](../crossing-splits.md) connects this lemma to cutwidth.
