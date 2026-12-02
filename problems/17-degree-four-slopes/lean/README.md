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
