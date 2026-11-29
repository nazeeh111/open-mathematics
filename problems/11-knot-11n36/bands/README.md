# Band surgeries on 11n36

The atlas diagram admits an explicit unoriented band to a knot with Alexander polynomial 1. Normalize the crossing labels of `Link("K11n36")` in SnapPy 3.3.2 and apply `Band([(6, 1), (10, 0), (10, 1)], [False], -1)`. The core crosses one original arc, passing below it, and the band has one negative half-twist in Spherogram's convention. The trace is a connected cobordism between two knots with one saddle, so it is nonorientable. Freedman's theorem caps the Alexander-trivial target with a locally flat disk. The resulting surface is a locally flat Möbius band. Since `det(11n36) = 67` is not a square, the Fox–Milnor condition excludes a locally flat slice disk. Thus the locally flat nonorientable four-genus is 1. Regina independently reaches the diagram signature of 11n34, the Conway knot, by Reidemeister moves up to reflection. The Alexander calculation suffices for the locally flat construction. See the independent certificate in [topological](../topological/).

## Search coverage

`search.py` enumerates bands with distinct attaching arcs and distinct crossed arcs. It visits every face-simple dual path within the requested bound, including longer-than-shortest paths and alternate choices of parallel dual edges. With `--repeated-faces` it visits additional edge-simple paths whose projected core returns to a face. In each face, the endpoints of the core's segments must pair without alternating around the face boundary. This is the chord-disjointness condition in a disk. The search assigns every over-or-under combination to the crossed arcs and every allowable half-twist within the requested bound. It does not enumerate projected cores with self-intersections or multiple transverse core intersections with the same original arc.

The forward screen first computes the determinant from a reduced signed Goeritz matrix. Regina recomputes the determinant of each square-determinant survivor from the Alexander polynomial. The remaining screens use the Fox–Milnor factor multiplicities, Goeritz signature, and knot Floer `tau` and `epsilon`. All bands that pass the Alexander screen retain their raw and simplified PD codes. The ribbon cache and census identification are numerical search aids. Candidate grouping by rounded volume is only for triage. A smooth result would require a verified slice target, for example a Reidemeister reduction to an unlink after oriented ribbon bands.

The further oriented searches in `ribbon.py` try every face-simple oriented split within the requested bounds. They check linking number, try Reidemeister simplification in Spherogram and Regina, check the ribbon cache, and record a nontrivial remaining knot if the other component simplifies away and the remaining knot passes the knot Floer screen. The stevedore positive control reduces to a two-component unlink. It is also the target of the Lee–Sabloff published mutant 11n44 band, recovered independently in `control-mutant.jsonl`.

The reverse search starts from the 158 nontrivial prime knots with at most 12 crossings assigned smooth orientable four-genus 0 in KnotInfo (snapshot `database-knotinfo==2026.11.2`). Their SnapPy names are in `slice-inputs.csv`. It matches determinant 67 and the integral Alexander polynomial of 11n36 up to sign, then attempts marked exterior identification. A matching named target would still need an isotopy certificate.

## Completed results

| Enumeration | Bands | Result |
|---|---:|---|
| Atlas face-simple paths with at most 2 crossed arcs and at most 5 half-twists | 10,939 | 302 surgeries passed the Fox–Milnor, signature and knot Floer screens. No unknot or ribbon identification. |
| Atlas face-simple paths with at most 3 crossed arcs and at most 5 half-twists | 52,451 | 1,338 surgeries passed those screens. No unknot or ribbon identification. This includes the preceding run up to 2 crossed arcs. |
| Atlas diagram and eight expanded 15–17 crossing diagrams, at most 1 crossed arc and at most 5 half-twists | 38,022 | 928 surgeries passed the exact Alexander and signature screens. This run did not apply knot Floer or geometric screening. |
| Atlas repeated-face paths with at most 4 crossed arcs and at most 5 half-twists | 10,352 | 225 surgeries passed those screens. No unknot or ribbon identification. |
| One oriented split from the named targets 13n341, 13n793, 13n1374 and two unnamed target diagrams | 50,484 | 8,912 splits gave linking number zero. No unlink or ribbon identification. |
| Reverse search from all 158 known slice prime knots of at most 12 crossings, at most 1 crossed arc and at most 3 half-twists | 240,284 | 153 determinant and Alexander matches. No marked exterior match to 11n36. |

The first four columns of the forward screen closed at square determinant, Fox–Milnor, signature zero, and `tau = epsilon = 0`, respectively. For the complete core-3 atlas run the counts are 2,430, 1,364, 1,364 and 1,338. For the repeated-face run they are 507, 232, 232 and 225. The Goeritz determinant and signature were cross-checked against exact Seifert matrices and the determinant against Regina for ten named knots including both mutants and the Conway and Kinoshita–Terasaka knots.

SnapPy attempted the ribbon cache separately for every post-screen candidate with solution type 1 or 2. The search never uses a rounded-volume representative to stand in for its other candidates at this stage. The representative-based `triage.jsonl` is an earlier snapshot for selecting further oriented searches. It groups diagrams numerically and can combine distinct knots with equal volumes. Targets it identifies include the Conway knot and 12n681, 13n341, 13n793, 13n1374 and 13n3578. The snapshot of KnotInfo assigns smooth orientable four-genus 1 to all five of those 12- and 13-crossing targets.

The observed bands establish the locally flat value. These bounded searches have not produced a smooth Möbius band or a smooth obstruction.

## Replay

Install the pinned packages in a Python 3.13 virtual environment and run from this directory.

```sh
python search.py K3a1 control-trefoil.jsonl --max-core 1 --max-twists 1 --identify
python search.py K11n44 control-mutant.jsonl --max-core 0 --max-twists 3 --identify
python search.py K11n36 atlas-shallow.jsonl --max-core 2 --max-twists 5 --identify
python search.py K11n36 atlas-wide.jsonl --max-core 4 --max-twists 9 --identify
python search.py K11n36 atlas-loops.jsonl --max-core 4 --max-twists 5 --identify --repeated-faces
python search.py K11n36 variation-wide.jsonl --max-core 3 --max-twists 5 --identify --variants 8
python search.py K11n36 variants-algebra.jsonl --max-core 1 --max-twists 5 --variants 8 --algebra-only
python triage.py atlas-wide.jsonl variation-wide.jsonl atlas-loops.jsonl --directory candidates > triage.jsonl
python ribbon.py K6a3 --max-core 1 > ribbon-control.jsonl
python ribbon.py K13n341 --max-core 2 > ribbon-K13n341.jsonl
python ribbon.py K13n1374 --max-core 2 > ribbon-K13n1374.jsonl
python ribbon.py K13n793 --max-core 2 > ribbon-K13n793.jsonl
python ribbon.py candidates/1-18.218558.json --max-core 1 > ribbon-1-18.218558.jsonl
python ribbon.py candidates/9-14.372960.json --max-core 1 > ribbon-9-14.372960.jsonl
python reverse.py --max-crossing 11 > reverse-to11.jsonl
python reverse.py --min-crossing 12 --shards 2 --shard 0 > reverse-12-even.jsonl
python reverse.py --min-crossing 12 --shards 2 --shard 1 > reverse-12-odd.jsonl
```

The high-bound `atlas-wide.jsonl` and `variation-wide.jsonl` are progress logs. The completed core-3 atlas count is diagram 0 of `variation-wide.jsonl`. A forward record containing `counts` marks a completed input diagram. A reverse record containing `tested` marks a completed source knot. Simplified PD representatives and numerical census identifications can vary with simplifier order and numerical behavior. The recorded input PD, raw banded PD and band coordinates are the reproducible data for specific candidates.

## Resuming the frozen wide searches

The two original wide JSONL runs were stopped after complete flushed records. `queue-plan.jsonl` gives exact inspected prefixes and remaining counts per diagram. The wide atlas inspected its first 93,447 of 384,723 ordered surgeries. Another 40,440 jobs after that prefix already appear in the completed core-3 atlas run, leaving 250,836 distinct trials in the wide atlas. The wide variation run completed diagram 0 and inspected 46,708 of 147,053 bands in diagram 1. The eight expanded-diagram input PDs are fixed by `variants-algebra.jsonl`.

`resume.py` orders work by the archived PD, projected core path, half-twist count, and height choices. It checks the archived bands against that order before using their last exported survivor as a conservative checkpoint. It writes each batch of results and the new cursor in one SQLite transaction. It caches knot Floer data by reflection-sensitive Regina diagram signature and ribbon lookups by decorated, orientation-sensitive triangulation signatures. The decoration retains the cusp marking. The numerical cache is a search aid.

In each fixed path, height choice, and twist parity, the absolute determinant has the form `|a ± 134 n|` with one unit of `n` per full twist. In the double branched cover of the complementary tangle, a full twist adds twice the original-knot filling slope, whose homology order is 67. Signed filling homology orders are linear in the slope before taking absolute values. The queue probes the determinant at two consecutive framings to fix the sign. If the probes fail to determine the sign, it computes the determinant of each band directly. With a cap, the first probe excludes any residue class modulo 134 that contains neither a desired square nor its negative. Every surviving job runs the exact Goeritz and Alexander calculations again. This only restricts the search to the stated determinant cap.

```sh
python resume.py atlas-wide --plan
python resume.py variation-wide --plan
python validate_queue.py
python resume.py atlas-wide --determinant-cap 25 --database local-atlas.sqlite3
python resume.py atlas-wide --status --database local-atlas.sqlite3
python resume.py atlas-wide --export --database local-atlas.sqlite3 > atlas-cap25-export.jsonl
```

The wide atlas run at determinant at most 25 is complete. Its cap covers determinants 1, 9 and 25 across all 384,723 ordinal positions. The archived continuation adds 1,080 Fox–Milnor survivors, of which 1,033 pass signature and knot Floer screens. It finds no unknot or ribbon-cache match. The remaining determinant values are outside this completed cap. The last three worker intervals finished in parallel in 127 seconds at the longest worker. Their detailed counts are in `queue-cap25-atlas-runs.jsonl`.

The same cap is complete through all 147,053 ordinal positions of expanded diagram 1. Its continuation adds 1,152 Fox–Milnor survivors and 1,137 signature and knot Floer passes, with no unknot or ribbon-cache match. The continuation took 266 seconds. The published cache has 42 exact marked canonical triangulation keys for the atlas and expanded capped runs combined.

The determinant-at-least-26 atlas run also completed. The 93,447-prefix archive and five subsequent intervals account for every ordinal through 384,722. After that prefix, 40,440 jobs reused core-3 coverage, 243,747 failed the determinant floor or square test, and 7,089 square-determinant jobs proceeded to direct evaluation. Of the latter, 2,037 passed Fox–Milnor and signature and 1,979 also passed the knot Floer screens. There was no unknot or ribbon-cache match. The pilot took 20 seconds and the three remaining worker streams each took at most 230 seconds excluding Python startup. The pass and its trial counts are in `queue-atlas-upper.jsonl` and `queue-atlas-upper-runs.jsonl`.

Together the two determinant ranges complete the wide atlas family of 384,723 bands. Its limits are core length four and nine half-twists in the standard 11-crossing diagram. The completed low cap on expanded diagram 1 leaves its determinant-at-least-26 branch unresolved. Wide calculations for the seven further expanded diagrams remain beyond the completed one-core algebraic screen. Neither an absent numerical identification nor a finite ribbon search obstructs a smooth Möbius band in general. The [high-crossing target search](ribbon-high/README.md) records four further oriented searches on three census-screened targets.

The uncapped and capped cursor labels are distinct. Use separate databases for parallel workers and disjoint `--start` and `--stop` ordinal intervals. Zero-based start is inclusive and stop is exclusive. Resume an interrupted worker with the same arguments and database. Supply `--diagram` to select a single expanded diagram. Use `--determinant-floor 26` to replay the higher-determinant atlas pass. Reuse the published marked lookups with `--seed-cache queue-cap25-cache.jsonl --seed-cache queue-atlas-upper-cache.jsonl`.

[Seong-Jin Lee, arXiv:2611.04243v1](https://arxiv.org/html/2611.04243v1), [Lee–Sabloff notebook and dataset](https://github.com/LeeJoPing/Mobius-Band-Search/tree/36844c9f3c6ece1e5f8208074bc6e5be3df9341f), [Dunfield–Gong](https://arxiv.org/abs/2512.21825), [KnotInfo](https://knotinfo.org/).
