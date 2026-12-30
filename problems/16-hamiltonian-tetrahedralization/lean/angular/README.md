# From a stacked polytope to the charge certificates

**Lean now derives the charge rules and both density bounds from straight geometry.** The two earlier checkers take `Lawful`, `Angles` or `Extremes` as hypotheses. The new spatial theorems construct those proofs. They use the original vertex coordinates, the supporting halfspaces, a triangulated far surface and the correspondence between that surface and the finite table. The proofs construct a planar chart and choose sides from geometric tests.

The result covers the charge and selection arguments in [the three-turn paper](../../three-turns.pdf). The rest of the construction and the general case of TOPP 29 lie outside these proofs.

## Entry points

All declarations below are in the `PlaneCharge` namespace.

| Result | Conclusion |
|---|---|
| [Spatial.ordinary_trace and Spatial.interior_trace](src/OpeningSelection.lean) | On a verified table, some complete row has a geometric witness for each of its two side indices. A repeated index is a singleton. |
| [Spatial.Witness.plain](src/OpeningSelection.lean) | On an unexpanded side, the witness gives a crossing of the actual open projected diagonals and one of the two explicit three-dimensional exchanges. `Exchange` proves both meshes, all four outside faces, the local order and exact intersections. |
| [Spatial.ordinary_density](src/OpeningCount.lean) | If a set of at least two sites carries more than twice its size minus three candidate and rim sides, some unexpanded candidate supplies the spatial exchange. The induced subgraph can include low-degree sites. |
| [Spatial.strip_density](src/OpeningCount.lean) | The incidence test on a qualifying strip group yields a geometric witness if the bound is exceeded. Both exceptional templates are instantiated in [OpeningCatalogue](src/OpeningCatalogue.lean). |
| [Spatial.growing and Spatial.free_or_aligned](src/OpeningSpokes.lean) | With two incident far triangles per spoke, a site of degree at least five admits an actual free-spoke exchange. At degree four, the alternative is alignment of the center with the two tips of a spoke. |
| [Catalogue.Outside.spatial, Inside.spatial, WithPoles.spatial and One.spatial](src/OpeningCatalogue.lean) | These four adapters apply the real-space argument to every declaration in [PlaneCatalogue](src/PlaneCatalogue.lean). [ImportAngles](ImportAngles.lean) checks each kind using a named existing case. |

The 444 conditional planar specializations consist of 84 ordinary openings, 350 primary interior tables, four additional two-support tables and six individual tests. Two of the 354 interior tables use the pole data. The two named theorems `Catalogue.width_three` and `Catalogue.width_five` give both a complete selection and a witness in each listed group, directly on the original projection.

## What the geometric proof uses

* [PlaneSide](src/PlaneSide.lean) works in real coordinates. For base `xy` and ordered tips `a,b`, both old triangles have positive signed area in their chosen order. The open diagonals cross exactly when both endpoint determinants are negative. The sum of those determinants is strictly negative. A blocked side therefore has exactly one nonnegative endpoint. Zero is handled explicitly.
* [PlaneFan](src/PlaneFan.lean) uses the determinant identity for four rays. At a charged spoke every other ray lies in the complementary sector. Two charged spokes that do not share a sector force opposite tips and an alignment, and leave no room for a fifth ray. Three charges are impossible at degree five or above. Two charged neighbors and any third neighbor rule out a strict linear maximum at their common site.
* [PlaneStrip](src/PlaneStrip.lean) treats an arbitrary finite list of intermediate sites, including the empty list. If a blocked base charges its right endpoint, the next base must do so too unless the intermediate site lies on the open segment of the poles. An unavailable strip thus has a charge at an old end. The argument needs no parity restriction. Parity enters separately in the passage construction.
* [PlaneExtreme](src/PlaneExtreme.lean) proves that a noncollinear finite set has three points uniquely maximizing suitable linear functionals. [PlaneCluster](src/PlaneCluster.lean) enlarges a qualifying set by all actual intermediate sites. The determinant identities prevent those new sites from being exposed. The three exposed old sites each receive at most one charge. [PlaneDensity](src/PlaneDensity.lean) transfers this count to the packed checker. [PlaneCount](src/PlaneCount.lean) separately proves the ordinary bound by deletion and the rim count.
* [OpeningChart](src/OpeningChart.lean) constructs an injective coordinate pair on the opening hyperplane. [OpeningFaces](src/OpeningFaces.lean) and [PlaneSector](src/PlaneSector.lean) lift a hypothetical extra ray in a triangular sector to a forbidden intersection of faces of the original cones. [OpeningRim](src/OpeningRim.lean) derives the rim restriction from extremality. [OpeningOrder](src/OpeningOrder.lean) and [OpeningStrip](src/OpeningStrip.lean) derive triangle signs and propagate the pole order through each strip. [OpeningOffers](src/OpeningOffers.lean) translates the resulting tests back into the original `Stacked.project` coordinates.

## Remaining inputs and limits

The spatial statements use the repository predicates `IsVertexSet`, `HullRows`, `Stacked`, `Opening` and `SurfaceAway`. In particular the far boundary coverage and its original face-to-face condition are input data. The opening is triangular. Other facets may be polygonal.

[Labelled](src/OpeningIncidence.lean) is a concrete incidence hypothesis. Each eligible old side has its two endpoint labels, a simple chain of vertices and two distinct pole sites. Every consecutive base with either pole must be an actual far triangle. The first and last spokes must recover the old side. Each tagged corner belongs to its recorded pair of face labels. The labels need not give a global bijection, nor is a common matching asserted. Rim labels name opening vertices. Eligible endpoints off the rim have at least five actual neighbors. The two dense cases additionally require the recorded poles of relevant expanded sides. The separate growing-spoke result uses only the two incident faces of each spoke and its degree bound.

[Witness](src/OpeningSelection.lean) has three alternatives.

1. A real crossing supplies the spatial exchange at a specific column.
2. An aligned inner point is identified on the actual projected segment. The four-cell ring replacement still needs a separate proof.
3. A proper expansion of a side with its special bit set is identified. In the two density boards the mask includes the six links excluded in that branch and sides 16 and 17. The branch hypotheses must exclude growth of the six links. Availability of 16 and 17 upon expansion uses the paper's separate same-row passage argument.

The finite input reconstruction, choice of branch, passage and cycle checks, lifting through all strips, assembly of two simultaneous changes for all three turns, and the sharpness results remain outside these declarations. In the six individual cases the proof is for the branch where each relevant good site has increased in degree.

**Why that last hypothesis matters.** For `W3F51Skip49`, `W5F50Skip52` and `W5F51Skip49`, site 19 stays at degree four in the marked-strip construction. The only opposite links that could raise its degree are 42, 57, 74 and 76. Each meets the strip and none is an outermost rung. Subdivision of an incident spoke replaces its first neighbor. The paper therefore uses the expanded-candidate or intact-ring argument in those three cases. The six implications checked in Lean do not assert that all six branch hypotheses can occur. The density proof also assumes degree at least five at every eligible off-rim endpoint after filtering. The separate degree-four result does not remove this hypothesis from the count.

## Reproduction

Use the pinned Lean 4.19.0 toolchain and the Mathlib dependencies of [the geometry project](../geometry/lakefile.toml). With its package cache available, start here and choose a fresh output directory.

~~~sh
cd ../geometry
lake env python3 -B ../angular/rebuild.py --out .lake/angular-replay
~~~

[The build script](rebuild.py) resolves the project imports, checks 75 project files in dependency order with `--trust=0 -j1 -s 40000 -DwarningAsError=true` and runs [the report checker](reports.py). The output directory must be empty. Add `--list` to see the file order without compiling. The 25 angular sources and their consumer produce 529 and eight reports respectively. These cover 533 distinct declarations. Only `propext`, `Classical.choice` and `Quot.sound` occurred in the reports. This procedure uses the installed Mathlib objects.

[The spatial example](src/OpeningExample.lean) applies the argument to a five-vertex bipyramid and a stacked apex. It computes all four neighbors of `y`, finds the two incident triangles of each spoke and excludes alignment using exact projected coordinates. Its conclusion `Example.actual_change` has no hypotheses. [PlaneTests](src/PlaneTests.lean) checks two simultaneous charges, a free central column, an alignment with no free base and a terminal alignment that cannot be used as an interior change.
