# Reproduce the geometry results

A $43\times26$ board holds **53** tiles of size $3\times7$. A recursive five-block rule stops at **52**, even when its gaps can hold arbitrary packings.

Run the examples in `problems/14-pallet-loading` with the Python and TeX files together. The Python checks use the standard library with assertions enabled and were tested on Python 3.14. The five positive integers give the board dimensions, tile sides and requested count. Quarter turns, real translations and boundary contact are allowed. See [why integer coordinates suffice](normalization.md).

## Two vacant squares

The [allowed waste theorem](waste-kernel.pdf) changes both tile lengths, then removes complete periods when the board is long enough. The example below has 40,405 original tiles. The smaller board uses 125. Both leave two unit squares empty.

```sh
python3 -B - <<'PY'
from test_waste_kernel import family
from waste_kernel import check_grids, encode, reduce_pallet, verify, verify_word

request = 20101, 20302, 100, 101, 40405
plan = reduce_pallet(*request)
core, grids = family(5)
assert core == plan.core and core.waste == 2
assert verify(*request, grids)
word = encode(*request, grids)
assert len(word) == 127 and word.count(b".") == 2
assert verify_word(*request, word)
assert not verify_word(*request, word[:-1])
original = plan.lift(grids)
assert check_grids(plan.original, original)
print(tuple(core), len(word), len(original))
PY
```

Expect `(56, 67, 5, 6, 125) 127 11`. The grid verifier checks dimensions, products and pairs of boxes. The word verifier scans the explicitly supplied short word. Neither enumerates 40,405 original tiles. The optional encoder expands the reduced grids. Generating words by complete search can be expensive. On instances settled by arithmetic, the output is a fixed yes or no instance and no geometric lifting claim applies.

```sh
python3 -B -m doctest waste_kernel.py
python3 -B -m unittest test_waste_kernel
python3 -B audit_waste_kernel.py
python3 -B audit_area_kernel.py
python3 -B audit_parallel_kernel.py
```

## How many rectangles group the tiles?

```sh
unset PYTHONOPTIMIZE
python3 -B - <<'PY'
from chain_barrier import capacity, example
from cyclic import verify_grids
for restricted in (True, False):
    n = capacity(2, 2, restricted=restricted)
    grids = example(2, 2, restricted=restricted)
    assert verify_grids(43, 26, 3, 7, n, grids)
    print(n, len(grids))
PY
```

Expect `52 2` and `53 11`, giving tiles and filled grids. Since $43\cdot26=53\cdot21+5$, the second packing is optimal. [Recursive chains](recursive-chains.pdf) proves the restricted upper bound. An optional Node.js check, `node audit_five_blocks.mjs`, computes the ordinary five-block optimum and bounds arbitrary gap fillings on small boards.

A split groups tiles into at least two rectangular children with disjoint interiors, each holding at least one tile. [The first split](first-split.pdf) proves that eight children suffice and are necessary at 53 tiles. One child can contain several grids.

```sh
python3 -B - <<'PY'
from wide_split import hierarchy, verify_hierarchy
for width in (337, 417):
    args = width, 62, 5, 16
    count, plan = hierarchy(*args)
    assert verify_hierarchy(*args, count, plan)
    print(width, count, plan.boxes)
PY
```

Expect `337 261 16` and `417 323 14`. The final column counts children at the root of a hierarchy minimizing the **largest** split in the tree. At width 417 the first split alone can have just two children.

## When a strip gains an extra tile

```sh
python3 -B - <<'PY'
import interlaced_columns as columns
import shifted_walls as walls
import sweep_bounds as sweeps
for rule, board, total in [
    (columns, (382, 193, 9, 31), 263),
    (columns, (391, 193, 9, 31), 270),
    (walls, (172, 236, 12, 13), 259),
    (sweeps, (529971, 20324, 210, 881), 58218),
    (sweeps, (530181, 20324, 210, 881), 58242),
]:
    cap, plan = rule.bounds(*board)
    assert cap == plan.count == total
    assert rule.verify(*board, total, plan)
    print(board, total)
PY
```

Each witness reaches its proved upper bound. The first two boards gain seven tiles across a strip holding six. The middle board fits 259 against an area limit of 260. The last pair gains 24 across a strip holding 23. The bounds can differ elsewhere. For example, `shifted_walls.bounds(1225, 2775, 32, 33)` gives a plan for 3,217 and an upper bound of 3,218.

## Supplying positions changes the question

A [projection](projections.pdf) fixes tile intervals on sampled lines. Dividing by the tile sides’ greatest common divisor, four, and rounding walls down gives a $10\times10$ board with $5\times2$ horizontal tiles. On sampled columns 1 and 6, require `depth` stacked tiles starting at height zero.

```sh
python3 -B - <<'PY'
from projection_verifier import verify_projections
from projection_grids import realize
from cyclic import verify_grids
board = 41, 43, 20, 8
for depth in (2, 3):
    slots = 1, 2, [(0, 2, 0, depth)], []
    accepted = verify_projections(*board, 5, *slots)
    assert accepted == (depth == 3)
    print(depth, accepted)
    if accepted:
        h, v = realize(*board, 5, *slots)
        assert verify_grids(*board, 6, h + v)
PY
```

Expect `2 False` and `3 True`. Four slots cannot certify five tiles. The second list certifies five by realizing all six slots. Rejection concerns the list alone.

The PSPACE-completeness result in [Affine projections](affine-projections.pdf) concerns periodic prescriptions given as extra input. With cuts supplied, `python3 -B affine_cut_reader.py` tests 31 coordinate queries on $2^{97}$ layers described by 577 records.

## What can a larger board guarantee?

```sh
python3 -B inverse_areas.py 7742 7742 45 91 14637
python3 -B inverse_areas.py 11837 11837 45 91 34216 --tile 34215
```

The first command returns `NO`. Together with the three-grid packing in [Inverse areas](inverse-areas.pdf), this puts the smaller square’s optimum between 14,631 and 14,636. The second returns `YES` and the last tile `[3782, 3556, 45, 91]` as lower-left coordinates, width and height. Indices start at zero.

Once both reduced walls are at least $10^{23}$ times the reduced tile area, [Uniform walls](uniform-walls.pdf) decides every count **below** the area floor. Try the three requests around that floor.

```sh
python3 -B - <<'PY'
from uniform_walls import UNIFORM, classify
W = 6 * UNIFORM + 1
n = W * W // 6
print([classify(W, W, 2, 3, k) for k in (n-1, n, n+1)])
PY
```

Expect `[True, None, False]`. Here `None` leaves the floor undecided by this method.

## Focused checks by paper

Use `python3 -B -m unittest` before each row’s module names and `python3 -B` before each Python audit. Here is the first-split replay.

```sh
python3 -B -m unittest test_first_split test_wide_split
python3 -B audit_first_split.py --reference --wide
```

Audits sometimes expand many layouts for comparison. The general bounds come from the proofs.

| Paper | Test modules | Further checks |
|---|---|---|
| [Recursive chains](recursive-chains.pdf) | [`test_chains`](test_chains.py) | `audit_chains.py` checks compression, shared children and the five-block examples. |
| [First split](first-split.pdf) | [`test_first_split`](test_first_split.py) [`test_wide_split`](test_wide_split.py) | The [audit above](audit_first_split.py) finds 12 area-optimal layouts on $43\times26$ and compares two-band constructions. |
| [Two projections](projections.pdf) | [`test_projection_verifier`](test_projection_verifier.py) [`test_projection_grids`](test_projection_grids.py) | `audit_projections.py`, `audit_reach.py` and `audit_completion.py` compare small instances with explicit searches. `audit_projection_verifier.py` and `audit_projection_grids.py` check the decision and reconstructed geometry. |
| [Affine projections](affine-projections.pdf) | — | Run `bash check-affine-projections.sh core` and `bash check-affine-projections.sh narrow` for reductions and readers. Both need `shasum`. Selected comparisons expand millions of layers. |
| [Shifted walls](shifted-walls.pdf) | [`test_shifted_walls`](test_shifted_walls.py) | The `test_frame_with_loss_two` method checks the 40,669-tile frame in both axis orders. |
| [Ordered crossings](ordered-crossings.pdf) | — | `audit_ordered_crossings.py` checks integer tables and sweeps the constructed grids and gaps. The quadratic test decides the table problem. Converting counts into packings needs extra hypotheses. |
| [Reflected crossings](reflected-crossings.pdf) | — | `python3 -B -m doctest reflected_crossings.py` tests a packing, an exclusion and an inconclusive case. `reflected_profile.py` checks signed counts only. `audit_reflected_crossings.py` also checks physical layouts. Tile ranks here start at **one**. |
| [Displacement](displacement.pdf) | [`test_displacement`](test_displacement.py) | `audit_displacement.py`, `audit_displacement_bounds.py`, `between.py` and `audit_transfer.py` test heights, bounds and transfer graphs. `marker_histories.py` checks 2,412 tiles on $899\times1479$ and counts candidate histories. Excluding 2,413 also uses the paper’s geometric order argument. |
| [Interlaced columns](interlaced-columns.pdf) | [`test_interlaced_columns`](test_interlaced_columns.py) | `audit_interlaced_columns.py` checks 1,833 boards and reconstructs 72 layouts. |
| [Two sweeps](linear-sweeps.pdf) | [`test_sweep_bounds`](test_sweep_bounds.py) [`test_sweep_thresholds`](test_sweep_thresholds.py) [`test_sweep_review`](test_sweep_review.py) | `check_linear_sweeps.py`, `check_grouped_sweeps.py`, `check_stage_sequences.py` and `check_width_range.py` compare stages, schedules and width ranges. |
| [Prescribed holes](prescribed-holes.pdf) | [`test_annulus`](test_annulus.py) | `test_annulus.py --full`, `audit_hole_profiles.py` and `audit_hole_frames.py` check frames, including the $7\times7$ hole that breaks a tiling when shifted one unit. The one-hole rule requires coprime sides and margins of at least twice the tile area. |
| [Tight corners](tight-corners.pdf) | [`test_corners`](test_corners.py) | `audit_corner_obstruction.py --project` compares 1,412 blocks with the paired-strip reader. The obstruction applies to recursive chains. |
| [Inverse areas](inverse-areas.pdf) | [`test_inverse_areas`](test_inverse_areas.py) | `check_rates.py`, `three_grid_lower.py` and `audit_areas.py` test the one-row bound, lower construction and matched areas. |
| [Uniform walls](uniform-walls.pdf) | [`test_uniform_walls`](test_uniform_walls.py) | `sh verify_uniform.sh` includes these tests. `sh verify_uniform.sh --extended` adds physical replays that can take hours. |
| [Unit squares and obstacles](unit-obstacles.pdf) | [`test_unit_obstacles`](test_unit_obstacles.py) | `audit_unit_examples.py`, `audit_unit_bounds.py`, `audit_unit_events.py`, `audit_unit_regions.py` and `audit_unit_frozen.py` check figures, bounds, paths and fixed grids. The 55-square example uses one path pair once in each sweep. |

The NP-complete pallet variant in the last paper fixes **all** horizontal tiles. Its [verifier](unit_obstacles.py) checks grids against obstacles. The general search over grid endpoints is given in the proof only. These results leave the [five-integer problem](README.md) open.
