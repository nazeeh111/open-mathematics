# Sliceness of band targets in the Dunfield–Gong census

The [full comparison through 18 crossings](full-summary.json) matched 888 of 965 diagram signatures to 80 census knots. All 80 are smoothly nonslice. Of these, 76 are topologically nonslice and four are topologically slice. The [77 unmatched diagrams](unmatched-18.jsonl) retain their exact PDs and band data.

The 19-crossing comparison tested 22 diagram–census pairs after screening by determinant and numerical volume. Three pairs had a meridian-preserving isometry. Of these, 19nh_005984665 and 19nh_078279860 are topologically nonslice by the Herald–Kirk–Livingston obstructions `(2, 3)` and `(2, 7)`, respectively. None of the three known-ribbon neighbors matched. The third match identifies the residual diagram as **19nh_000055346**, whose smooth sliceness and ribbon status the census lists as unknown. Its Alexander polynomial is 1 and it is topologically slice. The other row, 19nh_000055347, shares the determinant and numerical volume but has a different marked exterior. The [exact band and peripheral replay](replay.py) starts at the SnapPy atlas diagram of 11n36 and identifies the raw band output with the [19-crossing census diagram](19nh_000055346.json). [Marked comparison and census statuses](full-19-summary.json)

The named leads in the earlier search are smoothly nonslice according to the Dunfield–Gong data. Several representative exclusions are listed below. The census distinguishes smooth sliceness, ribbon status and topological sliceness. Its values are 1 for yes, −1 for no and 0 for unknown. [Dunfield–Gong](https://arxiv.org/abs/2512.21825) · [Data archive](https://dataverse.harvard.edu/api/access/datafile/13283715)

| Target | Smoothly slice | Topologically slice | Census evidence |
|---|---|---|---|
| 11n34, the Conway knot | No | Yes | The Conway knot is smoothly nonslice. |
| 12n681 | No | No | `HKL_basic = (2, 5)` |
| 13n341 | No | No | `HKL_basic = (2, 11)` |
| 13n793 | No | No | `HKL_basic = (2, 7)` |
| 13n1374 | No | No | `HKL_basic = (2, 13)` |
| 13n3578 | No | No | `HKL_basic = (2, 7)` |
| 15n84319 | No | No | `HKL_basic = (3, 19)` |
| 16n281165 | No | No | `HKL_basic = (2, 3)` |

The [priority snapshot](priority-summary.json) compares 912 distinct band-output diagram signatures with all Dunfield–Gong classifications through 16 crossings and all rows of their unknown table at 17 and 18 crossings. There were 1,235 marked-isometry comparisons and 545 diagram matches, identifying 41 knots. All 41 are smoothly nonslice. Four are topologically slice: 11n34, 16n124759, 16n364999 and 16n446534. The latter three have a census band certificate to the Conway knot.

The two unnamed leads previously selected for further band searches are 15n84319 (determinant 1, volume about 18.218558) and 16n281165 (determinant 9, volume about 14.372960). Run `python replay.py` to confirm the marked identifications of the exact [earlier candidate diagrams](../bands/candidates/). It also checks 13n341 and 13n529. Both occur as band targets with determinant 121 and numerical volumes agreeing to more than 45 digits, but their marked exteriors are distinct. [Representative inputs](cases.json)

## Matching and replay

Each survivor with `tau = epsilon = 0` was deduplicated by its Regina diagram signature. For each surviving hyperbolic computation, the knot determinant and numerical volume within $10^{-5}$ of a census row select pairs to compare. An identification requires a peripheral isometry whose meridional slope is preserved. This allows mirrors, which have the same sliceness status. The recorded high-precision volume errors supplement the peripheral checks. These calculations use unverified SnapPy geometry, and lack of a match does not exclude a target that was numerically missed or is outside the census.

The public ZIP contains a geometry table through 18 crossings and a larger sliceness table. The range extractor fetches the two compressed members and checks the ZIP CRCs. The raw tables are large and live under `.work/`.

```sh
python fetch.py
python check.py .work/plausibly_slice.csv.bz2 .work/plausible_knots.csv.bz2 \
  ../bands/atlas-wide.jsonl ../bands/variation-wide.jsonl \
  ../bands/atlas-loops.jsonl ../bands/atlas-shallow.jsonl \
  --through-summary full-summary.json > .work/matches.jsonl
```

To replay the priority comparison, use `python fetch.py --priority` and substitute `.work/priority.bz2` for the first table argument and pin `priority-summary.json`. This downloads the 16-crossing and unknown tables instead of the full classifications.

Use SnapPy 3.3.2 and Regina 7.4.1. The checker records log checksums, matching candidate diagrams and peripheral matrices, any isometry failures, and the total counts from the snapshot it reads. The forward logs can grow as the search continues.

To reproduce the full 19-crossing comparison, fetch the additional geometry member with `python fetch.py --nineteen`. Given the full classification table, run:

```sh
python scan19.py unmatched-18.jsonl .work/plausibly_slice.csv.bz2 \
  .work/plausible_knots_19.csv.bz2 --include-nonslice
```

This screens the full status table by determinant and numerical volume, then tests each shortlisted pair separately for a meridian-preserving isometry. Omit the optional flag to compare only the known-slice and unknown rows.

An independent **combinatorial certificate** identifies this particular
19-crossing target up to mirror. Run `python move_check.py` with Regina
7.4.1 and Spherogram 2.4.1. The program builds the two ideal knot
complements from the planar diagrams and checks every edge, axis and
intermediate signature in the [move list](move-paths.json). Five moves
on the band side and seven on the census side reach the same
21-tetrahedron triangulation. The knot-complement theorem identifies the
knots; reflection leaves the disk question invariant. The separate
numerical comparisons above still have the stated scope.
[Gordon and Luecke](https://doi.org/10.1090/S0273-0979-1989-15706-6)
