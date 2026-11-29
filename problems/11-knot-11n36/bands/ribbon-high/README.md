# Oriented ribbon tests on high-crossing targets

The first-band surgeries on 11n36 produced these diagrams. They were selected from the [77 diagrams without a match through 18 crossings](../../census/unmatched-18.jsonl) by the available projection size and Seifert genus. Two sample targets had no determinant-and-volume shortlist match through 19 crossings. The third matches the marked exterior of Dunfield–Gong 19nh_000055346, with unknown smooth sliceness. Its census PD is a different, shorter diagram of the same target. The marked identification and the volume twin are recorded in the [19-crossing census check](../../census/full-19-summary.json).

| Diagram tested | Maximum crossed arcs in the core | Oriented splits | Linking number zero |
|---|---:|---:|---:|
| 19nh_000055346 census diagram | 2 | 24,533 | 4,223 |
| Determinant 1, volume near 17.540097, band-produced diagram | 1 | 5,234 | 938 |
| Determinant 1, volume near 22.438900 | 1 | 4,510 | 808 |
| Determinant 9, volume near 26.966924 | 1 | 4,460 | 748 |

The maximum was five signed half-twists in every case. The projected paths are face-simple. The searches checked every oriented split in those bounds, then tried local Reidemeister simplification and the marked ribbon cache on the linking-zero outputs. There was no unlink or ribbon-cache match.

The follow-up examines two-band routes where the first split simplifies to a remaining knot and a separate unknot. It applies the first-stage knot Floer screen and the Fox–Milnor screen to the remaining knot. Diagrams with the same oriented Regina signature or marked exterior as an existing target do not start a new search. A new candidate would be tried with one more band in a single face and at most five half-twists. None of the four searches supplied a distinct remaining knot that passed these screens. A second band on a first-stage link whose two components did not split is outside this scope.

Run these commands from [the bands directory](../).

```sh
python ribbon.py ../census/19nh_000055346.json --max-core 2 > ribbon-high/19nh_000055346-first.jsonl
python ribbon.py ribbon-high/det1-volume17.540097.json --max-core 1 > ribbon-high/det1-volume17.540097-first.jsonl
python ribbon.py ribbon-high/det1-volume22.438900.json --max-core 1 --exact-cache > ribbon-high/det1-volume22.438900-first.jsonl
python ribbon.py ribbon-high/det9-volume26.966924.json --max-core 1 --exact-cache > ribbon-high/det9-volume26.966924-first.jsonl
for file in ribbon-high/*-first.jsonl; do
    python ribbon_followup.py "$file" > "${file%-first.jsonl}-second.jsonl"
done
```
