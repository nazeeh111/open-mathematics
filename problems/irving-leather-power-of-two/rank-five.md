# Bounded directional-rank tier

`rank-five.py` is an independent relaxation for normalized full-cut lattice ranks exactly 5, 6, 7 and 8. It does not assert new mathematical results. It combines the reviewed middle-cut and head-embedding arguments with existing cost/market bounds.

The helper `rank-five-base.py` is a frozen copy of `rank-three.py` taken when this task began. Only its imports, canonicalization, expansion and previously established cap functions are reused; its `run()` is not called. Neither file changes `rank-three.py` or any other research source.

For each outward rank q=2,3,4 the driver enumerates every naturally labeled q-element poset of width at most two and every assignment of the four original unit-removal thresholds to a join-irreducible or infinity. A minimal join-irreducible must first remove at least two original marks. All nonempty ideals yield removed-unit sets K. For each forced subset S, the surviving full cuts are the principal filter containing the union of the thresholds' principal ideals. Their rank is q minus that union's size; an infinite threshold gives no cuts.

It keeps all signatures after deduplicating only identical constraints: pair multiplicities, presence of exact triple K, and forced-subset residual ranks. For a pair multiplicity 0,1,2 the allowed coefficients are respectively {0,1,2,3}, {3,4}, {6}; these were independently checked by exhaustive four-person histories and direct ideal counting. If no K is exactly a triple T, its outward restriction has width at most two. Otherwise only the general conditional six-person cap is used.

Inputs are the no-cut width caps, the recorded unique-cut table, the two-cut table, the independently established rank-two ceiling252 and rank-three ceiling264, the unconditional `joint-cut.txt` budget table, the six-person frontiers and `balanced-four-data.cpp`. All eight-person rows and whole/full-live completion caps also intersect the unconditional budget cap. Independent choices of signatures on the two sides and aggregation of rows can only enlarge the maximum.

Only costs 4q through 48 minus four times the minimum opposite rank are built. A middle cut gives pairs(q_left,q_right)=(2,3),(3,3),(3,4),(4,4). Lower-rank classes must be combined separately if stating an at-most-rank result. The output includes the maximizing width-four join and its side budgets. `COMPLETE` is emitted only after every feasible split for that comparison has been checked; `INCOMPLETE` supplies no ceiling for an unfinished comparison.

Run from this directory:

```sh
c++ -O3 -std=c++17 balanced-four-data.cpp -o balanced-four-data.local
python3 rank-five.py --seconds 600 --max-q 4 > rank-five-refined.txt
```

The deadline includes the C++ subprocess and joins. As with the parent computation, the degree theorem and reported small-order maxima are inputs, not reproved here. The first 120-second constant-row diagnostic in `rank-five.local.txt` is superseded by the cost-dependent replay.

## Cost/conditioned refinement pass

The current driver additionally reads the verified at-most-two-cut budget row and the exact rank-three budget row from `rank-three-budgets.txt`. The latter is combined with252 for lower-rank classes before use as an at-most-rank-three cap. All outward eight-person completion rows are now `min(252,joint[c])`, using the established unconditional f=1 bound, regardless of q. This supersedes the weaker252/264 completion rows described above;264 remains an input for forced-subset residuals of rank three.

With `--condition`, the driver calls `refined-four.condition(0,rows)` using the exact `six-cost-frontiers.txt`, then intersects both join scores at the actual budget and labeled `(coefficient vector, opposite exhausted-cell pattern)`. Missing keys leave the directional score unchanged. This is the same safe per-key intersection used by the balanced driver. The callback subprocess obeys the remaining overall deadline. Run:

```sh
python3 rank-five.py --seconds 900 --condition > rank-five-conditioned.txt
```

The first cost-dependent pass is retained in `rank-five-refined.txt`: it completed exact-rank5/6/7/8 joins309,313,313,313 in266 seconds. These are superseded estimates, not an at-most-rank claim.

## Frozen conditioned result

The completed900-second-budget pass finished in412.24 seconds. Every feasible cost split was evaluated:

| Exact full-cut rank | Directional ranks | Validated join ceiling | First worst side costs |
|---|---|---:|---|
|5|2,3|290|8,40|
|6|3,3|308|24,24|
|7|3,4|309|24,24|
|8|4,4|313|22,26|

The previously established unrestricted311 bound may separately intersect the rank-eight313 estimate. This pass does not itself lower the overall311 ceiling or prove268 for these ranks. All input hashes remained unchanged during the completed run. Full output is `rank-five-conditioned.txt`; dependencies and independent checks are in `rank-five-inputs.json`.

The most specific next resource is the existing `partial-cells.condition`/`.for_pair` filter for opposite coefficients3 and4. This pass uses `refined-four.condition` dictionaries, hence propagates opposite exhausted6 cells but not those partial3/4 cells. The independent local resource proof gives two minimal edge masks for coefficient3 and four for coefficient4. Conditioning on these masks before permanent/first-event bounds could sharpen the hot splits above. No reduction from this proposed extra filter is claimed here. The implementation and numerical work are frozen after this pass.
