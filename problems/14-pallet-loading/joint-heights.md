# How to certify a tiling with holes

[Illustrated paper](joint-heights.pdf) · [TeX](joint-heights.tex) · [Source archive](joint-heights-arxiv.tar.gz) · [Reduction](flat_masks.py) · [Grid verifier](wide_masks.py)

**Every tileable disk has a short list of rectangular grids.** A grid is an array of equally oriented copies of the same tile. A disk is a union of unit squares with connected interior and connected complement. If the boundary lies on $k$ horizontal and vertical lines together, $O(k^8)$ grids suffice. The verifier works directly with binary dimensions, even when both wall lengths and both tile lengths have thousands of digits.

The same bound holds with **any number of interior holes** whose perimeter words vanish in both tiling groups. For rectangular holes this means each tile length divides a side of each hole. For any shape, trace the edge displacements around a hole, reduce modulo one tile length, combine consecutive displacements on the same axis and delete zeros. The list must disappear. Repeat for the other length. The branching example in Section 6 shows a two-hole case where the tree connecting the three contours has a branch between them.

| Assumption | What is guaranteed |
|---|---|
| Disk, or $t$ holes passing both perimeter tests | $O(k^8)$ grids suffice whenever a tiling exists |
| Same, with shorter tile length $a$ after removing the common divisor | Decision and construction in $(L+a)^{O(t+1)}$ time for binary input length $L$ |
| Coprime lengths and each remaining hole linked to the exterior by a chain of short rows or columns | A grid bound polynomial in $k$ and the summed lengths of these intervals rounded up in units of the tile area |

The first two results allow arbitrarily long intervals between the holes. The third allows holes that fail the word test. See Proposition 7.1 for its precise bound.

## Try a 4,097-bit tile length

Run from the problem directory with Python 3.10 or newer and the standard library.

~~~python
from flat_masks import Mask, prepare, solve, verify

b = 2**4096 + 1
region = Mask((0, 2*b, 4*b), (((0, 8),), ((0, 4),)))
plan = prepare(region, 2, b)
piece, = plan.pieces
assert piece.change.B == 5 and piece.mask.area == 60
grids = solve(region, 2, b, max_cells=100)
assert verify(region, 2, b, grids) and len(grids) == 6
~~~

The first tuple lists vertical lines. In each successive slab, the second tuple gives the occupied vertical intervals from bottom to top. Here the two slabs are each $2b$ wide and have heights eight and four.

The reduction keeps the short length 2 and changes the long one to 5. The reader tiles the new region of 60 cells and transfers the solution back. The final check uses the original coordinates.

## Two grids for a 12,293-bit tile count

In Figure 1 of the paper, a square of side $D$ is missing from the upper right of a square of side $2D$. The verifier can work directly on a grid list.

~~~python
from flat_masks import Mask, verify

a, b = 2, 2**4096 + 1
D = a*b*(2**4097 + 17)
region = Mask((0, D, 2*D), (((0, 2*D),), ((0, D),)))
grids = ((0, 0, D, 2*D, a, b), (D, 0, D, D, b, a))
assert verify(region, a, b, grids)
assert not verify(region, a, b, grids[:1])
assert (3*D*D//(a*b)).bit_length() == 12293
~~~

Each record gives the lower left coordinates, total width and height of the grid, and width and height of one tile. The verifier checks divisibility, containment in all relevant slabs, disjoint interiors and equality of total areas. It never lists the individual tiles.

## Three holes with a 4,101-bit tile count

Start with 30 rectangular cells in six columns. Delete two isolated cells and an L of three cells. Scale every width by $b=2^{4096}+1$ and every height by $2b$. Each of the three hole words vanishes for tile lengths $2,b$.

~~~python
from flat_masks import Mask, contours, prepare, verify

b = 2**4096 + 1
full = ((0, 10*b),)
region = Mask(
    tuple(i*b for i in range(7)),
    (full, ((0, 2*b), (4*b, 6*b), (8*b, 10*b)), full,
     ((0, 2*b), (6*b, 10*b)), ((0, 2*b), (4*b, 10*b)), full),
)
assert len(contours(region, 2, b)) == 3
plan = prepare(region, 2, b)
piece, = plan.pieces
assert piece.mask.area == 450
grids = plan.solve(max_cells=500)
assert verify(region, 2, b, grids) and len(grids) == 25
assert (region.area // (2*b)).bit_length() == 4101
~~~

## What the reduction does

1. **Split by the common divisor.** Horizontal occupied intervals determine the residue of tile left sides. Vertical intervals determine the residue of bottoms. Translate and rescale each connected part of a residue pair separately.
2. **Control the distance between contours.** Each straight boundary run marks one vertex of a tree. A long unmarked path in the subtree between these marks would correspond to nested regions separated by layers of parallel tiles. Sliding these layers keeps the outermost and innermost regions fixed and shortens the path. The resulting paths between marks and branch points have at most three edges each.
3. **Shorten the gaps.** For coprime dimensions $a,b$ the period is $P=ab$. Remove whole periods between boundary lines while retaining a proved minimum distance. A simultaneous height bound in the two trees controls the reduced lists of tile positions at every prefix of a column. This lets one reconnect tall columns in parallel.
4. **Change the long tile side.** Keep the order of the remainders of the boundary coordinates modulo $b$. Shorten the gaps between them by multiples of $a$. The new long side is at most $a(k+1)$.
5. **Solve and lift.** Try short words between contours, allowing auxiliary edges at branch vertices. Test the resulting boundary assignments on the smaller region. Collapse grid endpoints onto retained indices, restore the old remainders, put the periods back at cuts through the interior of each shortened gap, and undo the common scaling.

The algorithm is polynomial in the input length and the numerical shorter reduced side **for fixed hole count**. The certificate theorem permits any number of holes and exponentially large tile sides. The count uses signed areas in auxiliary coordinates after the period reduction. It does not require that one run the search.

## Reader and scope

The [reader](flat_masks.py) uses [wide_masks.py](wide_masks.py), [stair_reader.py](stair_reader.py) and the [boundary label algorithm](boundary-labels.pdf) in [labeled.py](labeled.py). The checks use [join_channels.py](join_channels.py) as well.

- `contours(region, u, v)` checks connected interior and both hole word tests on compressed cells. It returns the boundary vertices of each hole. Invalid or unsupported inputs raise `ValueError`. The more restrictive `domain` helper tests only the disk or single rectangular hole case.
- `prepare(region, u, v)` returns `None` on arithmetic rejection. Otherwise it returns a reduction whose `pieces` have their own compressed masks. Square tiles use `squares` instead.
- `plan.lift(records)` takes one tuple of grid records per piece, in the reduced coordinates. It checks all records, lifts them to the original region and checks the result.
- `solve(region, u, v)` returns a checked grid list or `None` for impossibility on the supported domain. The optional `max_cells` bounds each explicit piece. Exceeding it raises `OverflowError` and gives no geometric decision.

## Checks

~~~sh
python3 -B audit_flat_masks.py
python3 -B audit_layers.py
python3 -B audit_window_joins.py
python3 -B audit_rank_areas.py
~~~

[Mask checks](audit_flat_masks.py) compare 1,338 decisions with direct exact cover, including 189 annuli, 252 instances with a nontrivial common divisor, and 717 bar instances. The categories overlap. They also check 18,690 retained levels and 31,904 inverse step pairs. A separate large example lifts ten grids from a region of 180 cells to a punctured region holding a 4,100-bit tile count.

[Layer checks](audit_layers.py) replay 36 nested paths and 234 layers, comparing 31,068 transported labels. They test 141 more decisions against exact cover, including 47 two-hole cases with point contacts and 47 nonrectangular holes. In the branching example from Section 6, the two holes start at $(6,8)$ and $(32,8)$. The reader recovers the prescribed assignment and produces a tiling of 258 rectangles.

[Window checks](audit_window_joins.py) construct 63 joins in 416 windows. Every change was tested against actual tile positions on both sides of the cut. With 160 alternating triples at one end and 160 alternating pairs at the other, the new construction uses 36 periods. The previous sufficient bound from the two unreduced lists was 321 periods.

[Signed areas](audit_rank_areas.py) tests the count in Section 5.2 on 1,800 tiled outlines. The test uses 11,704 grids and encounters 11,021 elementary cells whose directed area becomes negative. Grid areas remain positive, and both ways of adding the signed areas agree in every case.

## Why the pallet question is still open

For [TOPP 55](https://topp.openproblem.net/p55), the unoccupied cells are free to move. A sufficient condition for short grid certificates is a normalized integral packing with polynomially many rectangular pieces of waste, each bounded vacant component either a rectangle passing both perimeter tests or connected to the exterior by bridges of polynomial total cost. Some optima force [exponentially many interior vacancies](phase-strands.pdf#page=22). They require another argument.

[Problem overview](README.md) · [Paper index](PAPERS.md) · [Status and attribution](prior-work.md)
