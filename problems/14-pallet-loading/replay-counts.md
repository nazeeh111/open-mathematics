# Reproduce orientation counts and packing bounds

The [classifier](classify.py) rules out the upper count on **470 of 684** fixed Cover IIIB boards. A separate search supplies a checked packing one tile below each upper count. Together these establish 470 exact optima on this table. The other 214 upper requests remain undecided by this classifier.

[Five integers](#five-integers) · [Cover IIIB](#cover-iiib) · [Scale certificates](#scale-certificates) · [Sample and degree tests](#sample-and-degree-tests) · [Triangular widths](#triangular-widths) · [Holes and packets](#holes-and-packets) · [Integer parameters](#packing-records-with-four-integer-parameters) · [Masks](#several-holes-and-fractional-vacancies) · [Paper sizes](#paper-sizes)

Run the commands from `problems/14-pallet-loading` with the Python files, TeX sources and the local data file [fractional_109.txt](fractional_109.txt) together. The main Python checks use the standard library. The optional fractional optimization check requires NumPy and SciPy. The examples were tested with Python 3.14. Keep assertions enabled. The optional external comparisons use `curl`. Cover IIIB requires a C++17 compiler and the paper-size download uses `tar`.

## Five integers

Give the two board dimensions, two tile sides and requested total. Each tile can turn independently through a right angle. Real translations and boundary contact are allowed. [Normalization](normalization.md) explains the integer coordinates. A **split** $(k,l)$ fixes how many tiles have the long side horizontal ($k$) or vertical ($l$). In the five-integer problem only $k+l$ is fixed.

```sh
unset PYTHONOPTIMIZE
python3 -B classify.py 96 144 6 7 329
python3 -B classify.py 109 109 7 12 141
python3 -B classify.py 2860598462502 411563 19 27438 2258328796833
```

Read the JSON fields `result`, `proof` and `witness`. In order, the answers are `YES` by a rectangular split array, `NO` by the absence of a common sampled split, and `NO` by the [central residue bound](peak-bits.md). The last board has a 26-grid certificate at the preceding count. A null witness can accompany a decision computed by a bound. An unresolved request gives no conclusion about feasibility.

| Try after `python3 -B classify.py` | Result | First applicable proof |
|---|---|---|
| `164 135 23 7 137` | NO | Incompatible orientation counts |
| `214 116 11 17 132` | NO | No common sampled split |
| `112 101 13 7 124` | NO | Saturated line obstruction |
| `117 92 12 7 128` | NO | Incompatible degree profiles |
| `300 330 15 17 388` | YES | Endpoint split array |
| `199 69 10 13 105` | YES | Packet lane threshold |
| `4063 497 37 41 1331` | NO | Nine and four packets |
| `4064 497 37 41 1331` | YES | Nine and four packets |
| `80874 5102 221 341 5474` | YES | Residue windows with four grids |
| `80874 5102 221 341 5475` | NO | Residue windows |
| `7474 721 55 61 1606` | NO | Alternating signs |
| `25155 2847 121 129 4588` | NO | Consecutive counts |
| `133217147 1661884 11303 11223 1745252` | YES | Lifted schedule |

The [shared bounds](additional_bounds.py) use the original five integers. Both dispatchers include the [large-wall waste tests](waste-kernel.pdf). Array and lane coordinates returned through this dispatcher use the greatest common divisor of the tile sides as their unit. [These tests](test_additional_bounds.py) cover both large-wall thresholds, array verification, damaged certificates, axis changes and the finite-search limits. The [effective solver](effective.py) has separate completeness promises and can raise `SearchLimit`. See also [geometry replay](replay-geometry.md) and the [verification guide](verification.md).

**Other exact cases.** The [combined readers](packing_readers.py) check residue windows, alternating signs, consecutive widths, complementary sweeps, repeated grids, lifted schedules and low-rank prices. Their [replay guide](replay-corners.md) specifies which tests apply to the full five-input question. Tile addresses from individual readers are in physical units. The common `cyclic.Grid` record in the dispatcher uses gcd units. A short word is specific to the named reader.

## Cover IIIB

### Check three exact optima offline

The following smaller replay needs only the local files and a C++17 compiler. It checks the lower layouts and tests the adjacent counts without downloading any table.

```sh
BIN=$(mktemp -d)
c++ -O3 -std=c++17 five.cpp -o "$BIN/five"
python3 -B - "$BIN/five" <<'PY'
from subprocess import run
from sys import argv
from classify import classify
from compare_cover import geometry

boards = [(164,135,23,7,136), (109,109,12,7,140), (214,116,17,11,131)]
text = "".join(" ".join(map(str, row)) + "\n" for row in boards)
lines = run([argv[1]], input=text, capture_output=True,
            text=True, check=True).stdout.splitlines()
for (*dims, n), line in zip(boards, lines, strict=True):
    count, *data = map(int, line.split())
    assert count == n and len(data) % 6 == 0
    geometry(dims, n, [data[i:i+6] for i in range(0, len(data), 6)])
    result = classify(*dims, n+1)
    assert result.result == "NO"
    print(*dims, n, result.proof)
PY
```

The maxima are **136**, **140** and **131**, in that order. The case studies below explain the upper bounds.

### Get the three inputs

Use [Bhav Jain’s status table](https://raw.githubusercontent.com/BhavJain07/open-problems-results/f43c20a22a654d3e85a3ccdf5ce332f817278532/results/pallet-loading/status.tsv), [closed cases](https://raw.githubusercontent.com/BhavJain07/open-problems-results/f43c20a22a654d3e85a3ccdf5ce332f817278532/results/pallet-loading/closed.tsv) and [136-tile witness](https://raw.githubusercontent.com/BhavJain07/open-problems-results/f43c20a22a654d3e85a3ccdf5ce332f817278532/results/pallet-loading/witnesses/87_52_11_3.txt) from the same revision. Keep the files together with the names below. [The loader](compare_cover.py) checks all three SHA-256 digests, distinct keys, the closed subset, recorded waste and the witness coordinates.

```sh
unset PYTHONOPTIMIZE
DATA=$(mktemp -d)
base='https://raw.githubusercontent.com/BhavJain07/open-problems-results/f43c20a22a654d3e85a3ccdf5ce332f817278532/results/pallet-loading'
curl -fLsS "$base/status.tsv" -o "$DATA/status.tsv"
curl -fLsS "$base/closed.tsv" -o "$DATA/closed.tsv"
curl -fLsS "$base/witnesses/87_52_11_3.txt" -o "$DATA/87_52_11_3.txt"
c++ -O3 -std=c++17 five.cpp -o "$DATA/five"
c++ -O3 -std=c++17 check_degree_profiles.cpp -o "$DATA/profiles"
```

### Run the comparisons

Use the same shell so `DATA` retains its value. Each command below regenerates the lower layouts. For a shorter replay run just the first command. The final three also have small, local checks when called without any options.

```sh
python3 -B compare_cover.py "$DATA/status.tsv" "$DATA/closed.tsv" "$DATA/87_52_11_3.txt" --five "$DATA/five"
python3 -B audit_sampled_scales.py --cover "$DATA" --five "$DATA/five"
python3 -B audit_saturated_lines.py --cover "$DATA" --five "$DATA/five"
python3 -B audit_degree_profiles.py --cover "$DATA" --five "$DATA/five" --profiles "$DATA/profiles"
```

Each row supplies a lower count $N$ in `LB_RPA` and the adjacent upper request $N+1$ in `UB_2009`. The [five-block search](five.cpp) follows the recursive division of Birgin, Lobato and Morabito, cited in [the sample study](sampled-scales.pdf). The Python replay checks each returned grid's orientation, multiplicity, containment and separation. All 684 lower layouts attained $N$. A failed search for a layout would leave the lower bound unverified.

### Read the totals

The table counts **boards** on which the indicated test excluded every split at $N+1$. Each column reports its own total, so the columns overlap.

| Status in the pinned table | Boards | Original samples | Shared samples | Two rounds | Degree profiles | Classifier | Classifier undecided |
|---|---:|---:|---:|---:|---:|---:|---:|
| Jain reports exclusion | 158 | 108 | 108 | 129 | 132 | 133 | 25 |
| Recorded unknown | 525 | 225 | 249 | 316 | 331 | 336 | 189 |
| Earlier CPLEX result | 1 | 0 | 0 | 1 | 1 | 1 | 0 |
| **Total** | **684** | **333** | **357** | **446** | **464** | **470** | **214** |

* [Original sample comparison](compare_cover.py) computes capacities by direct integer convolution. Add `--standalone` to the first command to omit comparisons against the project classifier.
* [Shared samples](audit_sampled_scales.py) check all **94,354** candidate upper splits by a separate enumeration of fitting sums and ratios. The original test retains 619 splits. Requiring a common integer table across scales for each choice of unit retains 560.
* [Saturated lines](audit_saturated_lines.py) retain 369 splits after two rounds. Continuing until stabilization retains the same 369 on these inputs.
* [Degree profiles](audit_degree_profiles.py) retain 320 splits. The [C++ checker](check_degree_profiles.cpp) compares explicit degree lists against the Python results for 1,244 queries, comprising 684 lower layouts and the 560 first-round upper survivors. Both C++ helpers have limits tailored to this finite benchmark.
* The [classifier](classify.py) combines several theorems and reports its first successful test. Among its proof labels, 23 rejections use the shared sample test, 86 use saturated lines and 18 use degree profiles.

To try the C++ degree check on a single board, each input line specifies width, height, short side, long side, total and horizontal count. The helper accepts the small benchmark range defined in its [input checks](check_degree_profiles.cpp).

```sh
printf '117 92 7 12 128 80\n117 92 7 12 127 70\n' | "$DATA/profiles"
```

Expect `0` followed by `1`. The first split fails. For the second, [the degree tests](test_degree_profiles.py) supply a separate geometric layout of 127 tiles. A passing degree check alone would leave placement undecided.

The status labels describe the source snapshot. This replay checks the arithmetic and layouts independently of Jain’s search traces. Other studies have also solved benchmark cases, as discussed in [Saturated lines and degree lists](saturated-lines.pdf). These counts carry no claim of priority.

## Scale certificates

On a $164\times135$ pallet with $7\times23$ tiles the best common scale gives 137. Independent scales on the two walls exclude 137. At that total one inequality requires at least 102 horizontal tiles and the other allows at most 101. The lower layout from the [benchmark replay](#cover-iiib) therefore proves the optimum is 136.

```sh
python3 -B - <<'PY'
from scale_bounds import common, orientations, positive_pair, verify_pair
from scale_code import certificate, check

args = 164, 135, 23, 7, 137
assert common(*args[:4])[0] == 137
assert orientations(*args) is None
assert verify_pair(*args, positive_pair(*args))
code = certificate(*args)
assert check(*args, code)
assert not check(*args[:4], 136, code)
print(code)
PY
```

[Modular bounds](scale-bounds.pdf) explains the [scale search](scale_bounds.py) and [one-integer encoding](scale_code.py). [Equivalent scales](equivalent_scales.py) impose the stronger requirement that the fitting pairs of side counts stay the same in both directions. Those changes leave horizontal counts 102 through 112 in this example.

```sh
python3 -B -m unittest test_scale_bounds test_scale_code test_equivalent_scales test_scale_facets test_minimum_scales test_period_faces
python3 -B audit_scale_bounds.py
python3 -B audit_equivalent_scales.py
python3 -B audit_minimum_scales.py
python3 -B check_minimum_example.py
python3 -B audit_scale_comparison.py --project
```

| Independent calculation | Finite scope |
|---|---|
| [Direct modular bounds](audit_scale_bounds.py) | 307 boards, 1,553 totals and 30,975 scale tests |
| [Reversible changes](audit_equivalent_scales.py) | 575 boards and 31,884 splits, with 60 unattained infima |
| [Minimum lists](audit_minimum_scales.py) | 388 exhaustive instances and 157,321 points |
| [Minimum-list example](check_minimum_example.py) | 237 passing integer splits on $13\times10$ with $2\times3$ tiles |
| [Support comparison](audit_scale_comparison.py) | 11 comparison boards and both orientations of the A10 placement test |

The [facet](scale_facets.py), [minimum-list](minimum_scales.py) and [period-face](period_faces.py) routines answer different questions about preserving feasible integer splits and realizing selected counts. The direct [comparison program](scale_comparison.py) enumerates crossings on small instances. An optional stress test, `python3 -B audit_scales.py`, exercises the [large-wall](uniform_walls.py) and [inverse-distance](pumping.py) promises on inputs reaching a million bits. Allow extra time for these large integer operations.

## Sample and degree tests

The [sampled-scale test](sampled-scales.pdf) asks whether one horizontal count survives both choices of unit. On the $109\times109$ square with $7\times12$ tiles, a fractional placement of total mass 141 exists. Yet no integer split survives at 141. This distinction can be checked with exact arithmetic.

```sh
python3 -B check_fractional_109.py
python3 -B check_sampled_paper.py
python3 -B - <<'PY'
import sample_certificate as cert
from sample_split import split
from saturated_lines import partition_fits
from degree_profiles import finite_witness

for args in ((109,109,7,12,141), (214,116,11,17,132)):
    assert split(*args) is None
    proof = cert.exclusion(*args)
    assert cert.verify(*args, proof)
    assert not cert.verify(*args[:4], args[-1]-1, proof)
    print(list(map(len, proof)))
args = 117, 92, 7, 12, 128
assert partition_fits(*args, 80, cutoff=32)
assert finite_witness(*args, 80) is None
PY
```

The [fractional checker](check_fractional_109.py) verifies 1,840 weighted positions, 11,159 tight unit cells and a matching upper bound from all 20,188 placements. The [paper checker](check_sampled_paper.py) separately reads the certificate in the TeX source. The example using the [sparse generator](sample_certificate.py) prints group sizes `[8, 0, 0]` and `[3, 5, 2]` for the three possible systems. The classifier can retain additional redundant rows and still have a valid certificate. Its optional row lists use at most 32 entries per group and are emitted on inputs up to 32 bits per normalized component.

On $117\times92$ the [sample solver](sample_split.py) leaves only $(80,48)$. It passes the [saturation partition](saturated_lines.py) and fails [degree compatibility](degree_profiles.py). A surviving split still needs a packing. The [integer search](sample_lattice.py) uses exact arithmetic on bounded systems. The direct degree search may take exponentially many trials on unrestricted binary inputs. The classifier limits the orientation interval and each capacity interval to 256 entries and leaves an oversized search inconclusive.

```sh
python3 -B -m unittest test_split_patterns test_saturated_lines test_degree_profiles
python3 -B audit_sample_split.py
python3 -B audit_sample_certificate.py
python3 -B audit_sampled_scales.py
python3 -B audit_saturated_lines.py
python3 -B audit_degree_profiles.py
```

[Split search](audit_sample_split.py) checks 38,955 splits on 355 boards, including 30 direct integer programs. [Certificate checks](audit_sample_certificate.py) cover malformed rows and large exclusions through 2,001-bit parameters. The [saturation audit](audit_saturated_lines.py) checks 3,022 attainable nonempty splits on 95 tiny boards and 3,000 capacity comparisons. The [degree audit](audit_degree_profiles.py) checks 8,230 canonical targets, including 881 lists with three degrees. The [rectangular families](split_patterns.py) have explicit constructions and indexed grid access.

## Triangular widths

The width condition concerns the convex hull of pairs of long and short sides that fit along the board's width. The [profile solver](profile_splits.py) takes the shorter tile side first. It classifies all optimal splits on triangular widths. Below the optimum it can decline unsupported requests. A guillotine packing allows recursive edge-to-edge cuts through no tile interior.

```sh
python3 -B profile_splits.py 43 59 7 10 --split 10 24
python3 -B profile_fifteen.py 2 10 15
python3 -B profile_four.py 2 9 12 --guillotine
python3 -B profile_staircase.py 3 2 1 --grid 10
python3 -B profile_staircase.py 3 3 --vertical 24
```

| Example | Expected result |
|---|---|
| $43\times59$ with $7\times10$ tiles | Optimum 34. The horizontal counts are 4, 10, 16, 22 and 28. |
| [Fifteen-unit blocks](profile_fifteen.py) | At 15 vertical tiles on $30\times13$, ten horizontal tiles fit. Full cuts allow nine. |
| [Four long sides](profile_four.py) | The requested split $(9,12)$ on $30\times26$ fails the full-cut requirement. |
| [Staircase](profile_staircase.py) | The same split fits in eleven grids. Index 10 selects the last grid, counting from zero. |
| Staircase with 24 vertical tiles | Eight horizontal tiles fit on $63\times37$. |

The [minimum-grid theorem](profile-splits.pdf) gives the lower bound on the number of grids. A successful layout by itself gives an upper bound on that minimum. The [interleaved construction](interleaved-layers.pdf) handles further prescribed splits and uses arithmetic progressions of grids. Here is a comparison at fixed vertical count.

```sh
python3 -B - <<'PY'
from interleaved_cuts import opening
from interleaved_layers import verify

pair = opening(2, 12)
print(pair.problem, pair.vertical)
for result in (pair.guillotine, pair.unrestricted):
    assert verify(*pair.problem, result.horizontal, pair.vertical, result.plan)
    print(result.horizontal)
PY
```

Expect `(66, 32, 8, 11) 12` followed by `9` and `10`. [The cut comparison](interleaved_cuts.py) computes both maxima. [The layout verifier](interleaved_layers.py) checks the grid records and their counts.

```sh
python3 -B -m unittest test_profile_splits
python3 -B audit_profile_splits.py
python3 -B audit_guillotine.py
python3 -B audit_profile_four.py
python3 -B audit_profile_staircase.py --interop
python3 -B audit_interleaved_layers.py
python3 -B audit_interleaved_cuts.py
python3 -B audit_profiles.py
python3 -B check_interleaved_paper.py
```

| Check | Finite scope |
|---|---|
| [Orientation profiles](audit_profile_splits.py) | 135,527 decisions on 554 boards and 2,313 additional comparisons on 17 boards |
| [Fifteen-unit blocks](audit_guillotine.py) | 68,250 bounding-box comparisons, 11,388 splits and 6,993 expanded plans |
| [Four long sides](audit_profile_four.py) | 195 reduced and 29 original full-cut maxima, 8,595 split requests |
| [Staircase](audit_profile_staircase.py) | 798 feasible pairs out of 2,376 sampled pairs. The all-count check tries 5,964 vertical counts, including 42 above capacity. |
| [Interleaved layers](audit_interleaved_layers.py) | 114,625 requests on 483 boards and 56,255 witnesses. Separate large tests read 360 individual tiles. |
| [Interleaved cuts](audit_interleaved_cuts.py) | 5,814 plans in original units, 786 direct cell checks and nine middle thresholds |
| [Independent profiles](audit_profiles.py) and [paper figures](check_interleaved_paper.py) | 7,271 maxima and 95 printed grid tuples |

## Holes and packets

### One rectangular vacancy

The [one-hole solver](one_hole_splits.py) specifies a vacancy by its lower-left corner, width and height, in original units. This example fixes one empty square on a $46\times46$ board. Of the 141 tiles, exactly 48, 63, 78 or 93 can have the longer side horizontal.

```sh
python3 -B - <<'PY'
from one_hole_splits import spectrum, pack, verify

board = 46, 46, 3, 5
hole = 15, 15, 1, 1
counts = spectrum(*board, hole)
print(counts)
for k in range(counts.first, counts.last+1, counts.step):
    assert verify(*board, k, pack(*board, k, hole), hole)
PY
python3 -B audit_one_hole_splits.py --previous --limit 11
python3 -B check_one_hole_profiles.py --samples
python3 -B check_one_hole_boundaries.py
python3 -B check_one_hole_recovery.py
python3 -B check_one_hole_residues.py
python3 -B audit_row_totals.py
python3 -B audit_sliding_hole.py
```

The [one-hole paper](one-hole-splits.pdf) states the restrictions for larger vacancies. The [cell recursion](audit_one_hole_splits.py) tries 8,074 single-cell cases and 27,364 rectangular frames in the stated range. The [row-total audit](audit_row_totals.py) compares 2,644 lists. The [sliding-hole replay](audit_sliding_hole.py) checks 148,016 candidate origins.

For a hole at a prescribed position, [fixed_hole.py](fixed_hole.py) handles the more general [fixed-hole problem](fixed-hole-counts.pdf). The example below checks a 13-grid certificate for 26 horizontal tiles, with the remaining tiles vertical. The hole has width 12 and height one.

```sh
python3 -B - <<'PY'
from fixed_hole import pack, verify

args = 48, 35, 2, 3
hole = 17, 17, 12, 1
plan = pack(*args, 26, hole)
assert len(plan.grids) == 13 and verify(*args, 26, plan, hole)
PY
python3 -B audit_fixed_hole.py
python3 -B check_fixed_cover.py
```

The [fixed-hole audit](audit_fixed_hole.py) checks 72,794 direct cases. The [fractional cover replay](check_fixed_cover.py) decodes 182 starting positions and checks 25 double covers cell by cell. With NumPy and SciPy available, `python3 -B audit_fixed_fractional.py` also searches for fractional endpoints and verifies the recovered rational certificates using integers.

### Four projections

The [crossed-residue theorem](crossed-slots.pdf) concerns boards with residues $(1,k)$ modulo one tile side and $(k,1)$ modulo the other, with additional size and parameter hypotheses. It determines the optimum throughout its family for $k\le16$. The [reader](crossed_slots.py) uses **one-based** tile ranks in the original coordinates. Its public constructor selects a different pattern at a particular fourteen-vacancy threshold. An unsupported board raises `ValueError`. Within the supported family, `None` leaves the area floor undecided.

```sh
python3 -B - <<'PY'
from crossed_slots import maximum, tile_at
assert maximum(211, 109, 7, 9) == 364
assert maximum(274, 109, 7, 9) == 474
assert maximum(5126, 2089, 25, 36) == 11898
print(tile_at(5126, 2089, 25, 36, 11898, 4448))
PY
python3 -B -m doctest crossed_slots.py
python3 -B -m unittest test_crossed_slots
python3 -B audit_crossed_slots.py
python3 -B audit_crossed_masks.py
python3 -B audit_crossed_fourteen.py
python3 -B crossed_fractional.py
```

The [geometry audit](audit_crossed_slots.py) and [mask checks](audit_crossed_masks.py) test the projection argument. The [fourteen-vacancy audit](audit_crossed_fourteen.py) checks the individual tiles and the general construction. The [weighted construction](crossed_fractional.py) reaches 365 on the first board. A fractional packing there can use integer totals in each orientation, even though the ordinary optimum is 364.

### Packet widths and moving runs

A packet is a row or column of identically oriented tiles. In the [packet examples](packet-lanes.pdf), verify both sides of a width threshold. The [moving-runs checks](moving-runs.pdf) examine projections, consecutive layers and changes in active tracks.

```sh
python3 -B -m unittest test_additional_bounds test_face_lanes test_packet_limits
python3 -B check_prescribed_starts.py
python3 -B audit_moving_runs.py
python3 -B audit_moving_figures.py
python3 -B audit_return_blocks.py
python3 -B audit_activated_runs.py
```

[The equal-count packet tests](test_face_lanes.py) include 14,516 direct row comparisons. [Unequal counts](test_packet_limits.py) include 120 exact width checks and 97,292 grids. The [figure audit](audit_moving_figures.py) checks 5,481 tile addresses across the first three figures. The [activated-run reader](activated_runs.py) was tested on 64,320 layers across 80 boards.

### Packing records with four integer parameters

The [polygon construction](pallet-polygons.pdf) represents tile starts by affine formulas on bounded sets of integer points. In the [reader](polygon_layouts.py), `anchor(x, y)` returns the orientation of a tile starting exactly there, or `None`. The example prints `253 95 4 21 286 38 H`, giving the board dimensions, tile sides, total, number of parameter records and orientation at the origin.

```sh
python3 -B - <<'PY'
from polygon_layouts import Layout

p = Layout(1, 1, 5, 0)
print(p.W, p.H, p.a, p.b, p.count, len(list(p.terms(4))), p.anchor(0, 0))
PY
python3 -B audit_polygon_layouts.py
python3 -B audit_polygon_figures.py
python3 -B audit_weighted_steps.py
```

The [layout checks](audit_polygon_layouts.py) compare records with the width construction and test individual tile addresses. The [figure checks](audit_polygon_figures.py) cover four figures and 7,560 table rows across 504 stages. The [weighted-step checks](audit_weighted_steps.py) test the residue calculations separately.

### Several holes and fractional vacancies

The [wide-mask solver](wide_masks.py) describes an orthogonal region by the vertical intervals in each slab. `OutsideRange` means the input falls outside a decision guarantee. The [separated-hole solver](separated_masks.py) requires disjoint horizontal ranges for the prescribed holes. Run the following files directly, including those whose names start with `test_`.

```sh
python3 -B test_wide_masks.py
python3 -B test_mask_bounds.py
python3 -B test_optional_opening.py
python3 -B test_separated_masks.py
python3 -B test_mask_kernel.py
python3 -B audit_word_choices.py
python3 -B check_vacancy_weights.py
```

The [mask study](wide-masks.pdf) includes a [630-case separated-hole replay](test_separated_masks.py). The [kernel checks](test_mask_kernel.py) include 512 comparisons with independent minima. For the [weighted vacancy question](weighted-vacancy.pdf), [the exact arithmetic replay](check_vacancy_weights.py) checks 2,511,012 placement inequalities on 655 boards.

## Paper sizes

[Noel Friedrich’s data](https://github.com/noel-friedrich/paper-packing/tree/409da61bcb9ca1e5a601e90e242a7bf637c44995) supply the A-series layouts and weight maps. [The project layout](paper_grids.py) regroups his 1,038 A10 sheets on A0 into thirteen grids. The first three commands use the local files alone.

```sh
python3 -B classify.py 1189 841 37 26 1038
python3 -B classify.py 1189 841 37 26 1039
python3 -B -m unittest test_paper_grids
```

Expect `YES` and `NO`. To verify the source data independently, download the fixed revision and extract the directory containing the arrangements.

```sh
SHEETS=$(mktemp -d)
rev=409da61bcb9ca1e5a601e90e242a7bf637c44995
curl -fLsS "https://codeload.github.com/noel-friedrich/paper-packing/tar.gz/$rev" -o "$SHEETS/paper.tar.gz"
tar -xzf "$SHEETS/paper.tar.gz" -C "$SHEETS" "paper-packing-$rev/Am_in_An"
python3 -B check_friedrich.py "$SHEETS/paper-packing-$rev"
```

[The independent checker](check_friedrich.py) reads 66 instances and 4,115 placements, performs 951,387 pair comparisons and checks four weight maps. Adding `--skip-weights` keeps the layout and scaled-area checks. These finite replays do not resolve the general complexity of the five-integer problem.
