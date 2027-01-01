# Pallet loading papers by topic

[TOPP 55](https://topp.openproblem.net/p55) asks whether every feasible packing problem with five binary inputs has a short, efficiently checkable proof. **The general problem is open.** These research preprints address specific families, bounds and certificate formats.

For a small example, try [one vacancy on two pallets](vacancy-columns.md). The same ten bits verify packings at widely different scales. [Four sides](four-sides.md) explains which orders of the tiles around a window allow it to be filled. [Path labels](reading-transport.md) encode the effect of walking around tiles and [boundary labels](boundary-labels.md) give a tiler for certain regions with a hole.

For the general result, [start with the quasilinear bound](quasilinear.pdf). With normalized waste $K$, every feasible request has a certificate of $O((K+1)\log(K+2))$ bits, even with two exponentially long walls. Verification takes polynomial time in the input and certificate lengths. The numerical waste can still be exponential.

[The sharp partition bound](sharp-profiles.pdf) describes a different case where equality can be decided directly. [Minimum grid counts](baxter-grids.pdf) explains why explicitly listing even large blocks of identical tiles can take too much space. For a concrete example of reconstructing omitted tiles, try [twelve tiles that certify thirty-one](marked-lines.md).

Start with [the 61-bit example](replay-crossings.md) or [a packing built in ten steps](https://nazeeh111.github.io/research/pallet-loading/#sweep). For the underlying proofs, read [the signed reduction](diagonal-packets.pdf), [the sweep construction](prefix-sweeps.pdf) and [the reconstruction theorem](forced-crossings.pdf) in that order. The [uniform wall theorem](threshold.pdf) treats arbitrary residues with a separate restriction on wall length.

Each title opens a PDF. The **TeX** column opens its editable source. Each **archive** contains the single source file for an independent build. These are source bundles for preparation and review. An archive link makes no claim of an arXiv submission.

[Verification guide](verification.md) · [Lean scope](lean/README.md) · [Related work](prior-work.md) · [Problem overview](README.md)

- [Short certificates](#short-certificates)
- [The last tile and its vacancies](#the-last-tile-and-its-vacancies)
- [Widths and heights](#widths-and-heights)
- [Rows, columns and projections](#rows-columns-and-projections)
- [Crossings and staggered layouts](#crossings-and-staggered-layouts)
- [Fractional packing and prices](#fractional-packing-and-prices)

## Short certificates

| Paper | TeX | Archive |
|---|---|---|
| [A quasilinear certificate bound for binary pallet loading](quasilinear.pdf) | [TeX](quasilinear.tex) | [Archive](quasilinear-arxiv.tar.gz) |
| [Short tiling certificates for rectangles with holes](hole-ports.pdf) | [TeX](hole-ports.tex) | [Archive](hole-ports-arxiv.tar.gz) |
| [Polynomial grid certificates for rectangular tilings with holes](joint-heights.pdf) | [TeX](joint-heights.tex) | [Archive](joint-heights-arxiv.tar.gz) |
| [Interleaving four sides in a rectangle tiling](four-sides.pdf) | [TeX](four-sides.tex) | [Archive](four-sides-arxiv.tar.gz) |
| [Short descriptions of path labels in rectangle tilings with vacancies](transport.pdf) | [TeX](transport.tex) | [Archive](transport-arxiv.tar.gz) |
| [Boundary labels for rectangular tilings with holes and prescribed tile phases](boundary-labels.pdf) | [TeX](boundary-labels.tex) | [Archive](boundary-labels-arxiv.tar.gz) |
| [What vacancy counts determine in pallet loading](vacancy-columns.pdf) | [TeX](vacancy-columns.tex) | [Archive](vacancy-columns-arxiv.tar.gz) |
| [Reading paths in punctured rectangle tilings in polynomial bit time](bit-probes.pdf) | [TeX](bit-probes.tex) | [Archive](bit-probes-arxiv.tar.gz) |
| [Joining two openings in a strip tiled by rectangles](single-spare.pdf) | [TeX](single-spare.tex) | [Archive](single-spare-arxiv.tar.gz) |
| [Marked lines and quadratic certificates for pallet loading](marked-lines.pdf) | [TeX](marked-lines.tex) | [Archive](marked-lines-arxiv.tar.gz) |
| [What a vertical cut tells us about pallet loading](phase-strands.pdf) | [TeX](phase-strands.tex) | [Archive](phase-strands-arxiv.tar.gz) |
| [A uniform algorithm for tiling grid regions with a rectangle in two orientations](uniform-stairs.pdf) | [TeX](uniform-stairs.tex) | [Archive](uniform-stairs-arxiv.tar.gz) |
| [Forced crossings and short certificates for pallet loading](forced-crossings.pdf) | [TeX](forced-crossings.tex) | [Archive](forced-crossings-arxiv.tar.gz) |
| [Diagonal packets for pallet loading](diagonal-packets.pdf) | [TeX](diagonal-packets.tex) | [Archive](diagonal-packets-arxiv.tar.gz) |
| [Sweeping the last tile into place in binary pallet loading](prefix-sweeps.pdf) | [TeX](prefix-sweeps.tex) | [Archive](prefix-sweeps-arxiv.tar.gz) |
| [A logarithmic kernel for pallet loading by allowed waste](waste-kernel.pdf) | [TeX](waste-kernel.tex) | [Archive](waste-kernel-arxiv.tar.gz) |
| [The bit cost of checking pallet-loading certificates](word-cost.pdf) | [TeX](word-cost.tex) | [Archive](word-cost-arxiv.tar.gz) |
| [Uniform waste bounds and short certificates for pallet loading](pallet.pdf) | [TeX](pallet.tex) | [Archive](pallet-arxiv.tar.gz) |
| [Compressing recursive chains in pallet loading](recursive-chains.pdf) | [TeX](recursive-chains.tex) | [Archive](recursive-chains-arxiv.tar.gz) |
| [The first split in a pallet packing](first-split.pdf) | [TeX](first-split.tex) | [Archive](first-split-arxiv.tar.gz) |
| [Vacancy peaks in recursive pallet loading](chain-cuts.pdf) | [TeX](chain-cuts.tex) | [Archive](chain-cuts-arxiv.tar.gz) |
| [Short descriptions and the cost of full cuts in pallet loading](stair-records.pdf) | [TeX](stair-records.tex) | [Archive](stair-records-arxiv.tar.gz) |
| [How many integer parameters describe a pallet packing?](pallet-polygons.pdf) | [TeX](pallet-polygons.tex) | [Archive](pallet-polygons-arxiv.tar.gz) |
| [The sharp additive loss of four grids in pallet loading](grid-growth.pdf) | [TeX](grid-growth.tex) | [Archive](grid-growth-arxiv.tar.gz) |
| [Four homogeneous grids in pallet loading](corner-grids.pdf) | [TeX](corner-grids.tex) | [Archive](corner-grids-arxiv.tar.gz) |
| [Forced residue positions in pallet loading](central-hits.pdf) | [TeX](central-hits.tex) | [Archive](central-hits-arxiv.tar.gz) |
| [Full columns and short descriptions in pallet loading](channel-distance.pdf) | [TeX](channel-distance.tex) | [Archive](channel-distance-arxiv.tar.gz) |

## The last tile and its vacancies

| Paper | TeX | Archive |
|---|---|---|
| [Minimum grid counts and Baxter permutations in pallet loading](baxter-grids.pdf) | [TeX](baxter-grids.tex) | [Archive](baxter-grids-arxiv.tar.gz) |
| [Return levels and cyclic arrays in pallet loading](return-levels.pdf) | [TeX](return-levels.tex) | [Archive](return-levels-arxiv.tar.gz) |
| [Inverse intervals and perimeter bounds in pallet loading](inverse-intervals.pdf) | [TeX](inverse-intervals.tex) | [Archive](inverse-intervals-arxiv.tar.gz) |
| [A sharp two-fifths limit for binary pallet loading](two-fifths.pdf) | [TeX](two-fifths.tex) | [Archive](two-fifths-arxiv.tar.gz) |
| [Smaller uniform length thresholds for pallet loading](threshold.pdf) | [TeX](threshold.tex) | [Archive](threshold-arxiv.tar.gz) |
| [A uniform one-tile bound for pallet loading](uniform-walls.pdf) | [TeX](uniform-walls.tex) | [Archive](uniform-walls-arxiv.tar.gz) |
| [One tile below the area bound in pallet loading](below-area.pdf) | [TeX](below-area.tex) | [Archive](below-area-arxiv.tar.gz) |
| [Several vacancy residues in pallet loading](several-residues.pdf) | [TeX](several-residues.tex) | [Archive](several-residues-arxiv.tar.gz) |
| [Two-by-two vacancy tables in pallet loading](two-class-tables.pdf) | [TeX](two-class-tables.tex) | [Archive](two-class-tables-arxiv.tar.gz) |
| [Sharp leading constants for pallet loading near reciprocal steps](dense-checkerboards.pdf) | [TeX](dense-checkerboards.tex) | [Archive](dense-checkerboards-arxiv.tar.gz) |
| [Counting lattice sites in binary pallet loading](mesh-bound.pdf) | [TeX](mesh-bound.tex) | [Archive](mesh-bound-arxiv.tar.gz) |
| [Uncovered corners and boundary profiles in pallet loading](uncovered-corners.pdf) | [TeX](uncovered-corners.tex) | [Archive](uncovered-corners-arxiv.tar.gz) |
| [Pallet loading with equal residue signs](signed-strips.pdf) | [TeX](signed-strips.tex) | [Archive](signed-strips-arxiv.tar.gz) |
| [Pallet loading when a modular inverse is close to one half](inverse-half.pdf) | [TeX](inverse-half.tex) | [Archive](inverse-half-arxiv.tar.gz) |
| [An exact vacancy threshold for pallet loading with complementary residues](diagonal-arrays.pdf) | [TeX](diagonal-arrays.tex) | [Archive](diagonal-arrays-arxiv.tar.gz) |
| [Short strips for pallet loading](short-strips.pdf) | [TeX](short-strips.tex) | [Archive](short-strips-arxiv.tar.gz) |
| [Recursive pallet loading at two tight bar bounds](tight-corners.pdf) | [TeX](tight-corners.tex) | [Archive](tight-corners-arxiv.tar.gz) |
| [Two vacancy tables and exact thresholds in pallet loading](corner-pairs.pdf) | [TeX](corner-pairs.tex) | [Archive](corner-pairs-arxiv.tar.gz) |
| [Mixed vacancies and modular inverses in pallet loading](mixed-vacancies.pdf) | [TeX](mixed-vacancies.tex) | [Archive](mixed-vacancies-arxiv.tar.gz) |
| [Four signed projections and a sharp width for pallet loading](crossed-slots.pdf) | [TeX](crossed-slots.tex) | [Archive](crossed-slots-arxiv.tar.gz) |
| [Matching vacancy areas in pallet loading](inverse-areas.pdf) | [TeX](inverse-areas.tex) | [Archive](inverse-areas-arxiv.tar.gz) |
| [Short grid descriptions for tilings with prescribed holes](prescribed-holes.pdf) | [TeX](prescribed-holes.tex) | [Archive](prescribed-holes-arxiv.tar.gz) |
| [Orientation counts in a fixed rectangular frame](fixed-hole-counts.pdf) | [TeX](fixed-hole-counts.tex) | [Archive](fixed-hole-counts-arxiv.tar.gz) |
| [Orientation counts for rectangular tilings with one hole](one-hole-splits.pdf) | [TeX](one-hole-splits.tex) | [Archive](one-hole-splits-arxiv.tar.gz) |
| [Short grid descriptions for packing unit squares in orthogonal regions](unit-obstacles.pdf) | [TeX](unit-obstacles.tex) | [Archive](unit-obstacles-arxiv.tar.gz) |

## Widths and heights

| Paper | TeX | Archive |
|---|---|---|
| [A finite basis for pallet loading with one tile side fixed](fixed-side.pdf) | [TeX](fixed-side.tex) | [Archive](fixed-side-arxiv.tar.gz) |
| [Effective bounds for pallet loading with a variable long side](bar-equality.pdf) | [TeX](bar-equality.tex) | [Archive](bar-equality-arxiv.tar.gz) |
| [Pallet loading with tiles of short side three](short-three.pdf) | [TeX](short-three.tex) | [Archive](short-three-arxiv.tar.gz) |
| [Pallet loading below four long sides](four-heights.pdf) | [TeX](four-heights.tex) | [Archive](four-heights-arxiv.tar.gz) |
| [A sharp height threshold for pallet loading on long strips](long-strips.pdf) | [TeX](long-strips.tex) | [Archive](long-strips-arxiv.tar.gz) |
| [Consecutive optimal counts in pallet loading](consecutive-width.pdf) | [TeX](consecutive-width.tex) | [Archive](consecutive-width-arxiv.tar.gz) |
| [Two changes of optimum near a multiple of the long side](zero-width.pdf) | [TeX](zero-width.tex) | [Archive](zero-width-arxiv.tar.gz) |
| [One more row in pallet loading](displacement.pdf) | [TeX](displacement.tex) | [Archive](displacement-arxiv.tar.gz) |
| [A sharp width threshold for pallet loading with many bands](width-threshold.pdf) | [TeX](width-threshold.tex) | [Archive](width-threshold-arxiv.tar.gz) |
| [Pallet loading on multiples of the long side](long-multiples.pdf) | [TeX](long-multiples.tex) | [Archive](long-multiples-arxiv.tar.gz) |
| [Pallet loading with one change in each line capacity](one-change.pdf) | [TeX](one-change.tex) | [Archive](one-change-arxiv.tar.gz) |
| [Interlaced columns and a sharp width threshold in pallet loading](interlaced-columns.pdf) | [TeX](interlaced-columns.tex) | [Archive](interlaced-columns-arxiv.tar.gz) |
| [Short intervals and exact widths in pallet loading](short-covers.pdf) | [TeX](short-covers.tex) | [Archive](short-covers-arxiv.tar.gz) |
| [Two shifted walls in pallet loading](shifted-walls.pdf) | [TeX](shifted-walls.tex) | [Archive](shifted-walls-arxiv.tar.gz) |
| [Two sweeps and a width threshold with growing excess in pallet loading](linear-sweeps.pdf) | [TeX](linear-sweeps.tex) | [Archive](linear-sweeps-arxiv.tar.gz) |
| [Exact widths from repeated bands in pallet loading](repeated-bands.pdf) | [TeX](repeated-bands.tex) | [Archive](repeated-bands-arxiv.tar.gz) |
| [Nine blocks for an exact width in pallet loading](repeated-blocks.pdf) | [TeX](repeated-blocks.tex) | [Archive](repeated-blocks-arxiv.tar.gz) |
| [Circle covers and width reductions for pallet loading](turns.pdf) | [TeX](turns.tex) | [Archive](turns-arxiv.tar.gz) |
| [Several windings and exact widths in pallet loading](wide-windings.pdf) | [TeX](wide-windings.tex) | [Archive](wide-windings-arxiv.tar.gz) |
| [A sharp width threshold from two turns in pallet loading](winding-two.pdf) | [TeX](winding-two.tex) | [Archive](winding-two-arxiv.tar.gz) |
| [Pallet loading when a full column allows one tall tile](four-trials.pdf) | [TeX](four-trials.tex) | [Archive](four-trials-arxiv.tar.gz) |
| [Pallet loading with a majority of tall rows](tall-majority.pdf) | [TeX](tall-majority.tex) | [Archive](tall-majority-arxiv.tar.gz) |

## Rows, columns and projections

| Paper | TeX | Archive |
|---|---|---|
| [Sampling a pallet packing at every scale](sampled-scales.pdf) | [TeX](sampled-scales.tex) | [Archive](sampled-scales-arxiv.tar.gz) |
| [Optimizing modular upper bounds for pallet loading](scale-bounds.pdf) | [TeX](scale-bounds.tex) | [Archive](scale-bounds-arxiv.tar.gz) |
| [Saturated lines and degree lists in pallet loading](saturated-lines.pdf) | [TeX](saturated-lines.tex) | [Archive](saturated-lines-arxiv.tar.gz) |
| [Completing two projections of a pallet packing](projections.pdf) | [TeX](projections.tex) | [Archive](projections-arxiv.tar.gz) |
| [The complexity of completing pallet projections](affine-projections.pdf) | [TeX](affine-projections.tex) | [Archive](affine-projections-arxiv.tar.gz) |
| [Moving runs in pallet projections](moving-runs.pdf) | [TeX](moving-runs.tex) | [Archive](moving-runs-arxiv.tar.gz) |
| [Interval selection and repeated exchanges in pallet loading](intervals.pdf) | [TeX](intervals.tex) | [Archive](intervals-arxiv.tar.gz) |
| [Projected columns and matched intervals in pallet loading](matched-intervals.pdf) | [TeX](matched-intervals.tex) | [Archive](matched-intervals-arxiv.tar.gz) |
| [Orientation counts on pallets with a triangular width profile](profile-splits.pdf) | [TeX](profile-splits.tex) | [Archive](profile-splits-arxiv.tar.gz) |
| [Dividing projected intervals in pallet loading](layered-flows.pdf) | [TeX](layered-flows.tex) | [Archive](layered-flows-arxiv.tar.gz) |
| [Extending layers in pallet packings](layer-extension.pdf) | [TeX](layer-extension.tex) | [Archive](layer-extension-arxiv.tar.gz) |
| [Lifting residue schedules in pallet loading](lifted-schedule.pdf) | [TeX](lifted-schedule.tex) | [Archive](lifted-schedule-arxiv.tar.gz) |
| [A residue schedule for three-level pallet packings](residue-schedule.pdf) | [TeX](residue-schedule.tex) | [Archive](residue-schedule-arxiv.tar.gz) |
| [Four grids and a sharper projection bound for pallet loading](residue-windows.pdf) | [TeX](residue-windows.tex) | [Archive](residue-windows-arxiv.tar.gz) |
| [Grid certificates for pallet packings with fixed column counts](rank-grids.pdf) | [TeX](rank-grids.tex) | [Archive](rank-grids-arxiv.tar.gz) |
| [A shifting staircase for pallet loading](flexible-layers.pdf) | [TeX](flexible-layers.tex) | [Archive](flexible-layers-arxiv.tar.gz) |
| [Interleaved layers for prescribed orientations in pallet loading](interleaved-layers.pdf) | [TeX](interleaved-layers.tex) | [Archive](interleaved-layers-arxiv.tar.gz) |
| [Alternating signs across a block of pallet columns](signed-blocks.pdf) | [TeX](signed-blocks.tex) | [Archive](signed-blocks-arxiv.tar.gz) |
| [Horizontal ranks in pallet loading](horizontal-ranks.pdf) | [TeX](horizontal-ranks.tex) | [Archive](horizontal-ranks-arxiv.tar.gz) |
| [Sample order and exact counts in pallet loading](sample-order.pdf) | [TeX](sample-order.tex) | [Archive](sample-order-arxiv.tar.gz) |
| [Sampled phase words and the first excess in pallet loading](wall-words.pdf) | [TeX](wall-words.tex) | [Archive](wall-words-arxiv.tar.gz) |
| [When a pallet meets a weighted row bound](packet-lanes.pdf) | [TeX](packet-lanes.tex) | [Archive](packet-lanes-arxiv.tar.gz) |
| [When the track bound is sharp in pallet loading](track-bound.pdf) | [TeX](track-bound.tex) | [Archive](track-bound-arxiv.tar.gz) |
| [Forty-three lanes with two exceptional tracks](two-tracks.pdf) | [TeX](two-tracks.tex) | [Archive](two-tracks-arxiv.tar.gz) |
| [Locating a tile in a stretched pallet layout](track-stretch.pdf) | [TeX](track-stretch.tex) | [Archive](track-stretch-arxiv.tar.gz) |
| [Counting all the walks in a pallet packing](all-walks.pdf) | [TeX](all-walks.tex) | [Archive](all-walks-arxiv.tar.gz) |

## Crossings and staggered layouts

| Paper | TeX | Archive |
|---|---|---|
| [Counting crossings at a tight bar bound for pallet loading](crossing-ranks.pdf) | [TeX](crossing-ranks.tex) | [Archive](crossing-ranks-arxiv.tar.gz) |
| [Staggered grids and height obstructions in pallet loading](staggered-grids.pdf) | [TeX](staggered-grids.tex) | [Archive](staggered-grids-arxiv.tar.gz) |
| [Staggering equal rectangles across successive rows of a pallet](staggered-rows.pdf) | [TeX](staggered-rows.tex) | [Archive](staggered-rows-arxiv.tar.gz) |
| [When crossing times rule out pallet packings](crossing-times.pdf) | [TeX](crossing-times.tex) | [Archive](crossing-times-arxiv.tar.gz) |
| [Ordered crossings and a quadratic obstruction in pallet loading](ordered-crossings.pdf) | [TeX](ordered-crossings.tex) | [Archive](ordered-crossings-arxiv.tar.gz) |
| [Reflecting crossing tables in pallet loading](reflected-crossings.pdf) | [TeX](reflected-crossings.tex) | [Archive](reflected-crossings-arxiv.tar.gz) |
| [Paired crossings in pallet loading](paired-crossings.pdf) | [TeX](paired-crossings.tex) | [Archive](paired-crossings-arxiv.tar.gz) |
| [Successive crossings in pallet loading](successive-crossings.pdf) | [TeX](successive-crossings.tex) | [Archive](successive-crossings-arxiv.tar.gz) |
| [Band movements and sharp bounds for pallet loading](band-moves.pdf) | [TeX](band-moves.tex) | [Archive](band-moves-arxiv.tar.gz) |
| [Wide strips and narrow openings in tilings by one rectangle](wide-masks.pdf) | [TeX](wide-masks.tex) | [Archive](wide-masks-arxiv.tar.gz) |

## Fractional packing and prices

| Paper | TeX | Archive |
|---|---|---|
| [Equality in the partition relaxation for pallet loading](sharp-profiles.pdf) | [TeX](sharp-profiles.tex) | [Archive](sharp-profiles-arxiv.tar.gz) |
| [Fractional vertices at an integral optimum in pallet loading](fractional-vertices.pdf) | [TeX](fractional-vertices.tex) | [Archive](fractional-vertices-arxiv.tar.gz) |
| [What degree tests miss in pallet loading](packet-rounds.pdf) | [TeX](packet-rounds.tex) | [Archive](packet-rounds-arxiv.tar.gz) |
| [Two products of cell prices for pallet loading](marked-prices.pdf) | [TeX](marked-prices.tex) | [Archive](marked-prices-arxiv.tar.gz) |
| [The rank of optimal cell prices in pallet loading](price-ranks.pdf) | [TeX](price-ranks.tex) | [Archive](price-ranks-arxiv.tar.gz) |
| [Two bounds beyond the cover count in pallet loading](cover-prices.pdf) | [TeX](cover-prices.tex) | [Archive](cover-prices-arxiv.tar.gz) |
| [Fractional covers and tilings with one vacant cell](weighted-vacancy.pdf) | [TeX](weighted-vacancy.tex) | [Archive](weighted-vacancy-arxiv.tar.gz) |
| [Fractional pallet loading with an even number of short layers](even-layers.pdf) | [TeX](even-layers.tex) | [Archive](even-layers-arxiv.tar.gz) |
| [Fractional pallet loading with an odd number of short layers](odd-layers.pdf) | [TeX](odd-layers.tex) | [Archive](odd-layers-arxiv.tar.gz) |
| [Fractional pallet loading with two vacant cells](two-vacancies.pdf) | [TeX](two-vacancies.tex) | [Archive](two-vacancies-arxiv.tar.gz) |
| [Sharp thresholds for fractional pallet loading with small waste](three-units.pdf) | [TeX](three-units.tex) | [Archive](three-units-arxiv.tar.gz) |

## Check the collection

From this directory run `python3 -B check_collection.py`. It checks for a single listing of each paper, tests all three local links and byte-compares each archive member with its neighboring source. It also verifies the 61-bit drawing. See [the build instructions](verification.md) to typeset an archive. These checks establish the distribution of the files. Mathematical and formal verification have their own replays.
