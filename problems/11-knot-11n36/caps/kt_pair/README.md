# KT–unknot two-disk cap search

The inputs are the twenty retained diagrams from [covering-results.jsonl](../covering-results.jsonl) with one KT component and one unknot. The fixed source signatures and first-band provenance are in `targets.jsonl`. The shortest available diagram has 24 crossings, including 14 self-crossings on the KT component and 10 mixed crossings. These are diagram counts. The 20-crossing retained link with two unknot components is a separate case.

An oriented saddle attached twice to one component gives a three-component link. A saddle on KT followed by a cap of the three-component unlink gives two disjoint disks for the original link. A saddle on the unknot followed by a cap of split KT and two unknots also works, since the KT disk can be placed in a ball separate from the unknot disks. The second route has a different Jones polynomial from the three-component unlink.

For each core, the search tries every over/under choice and uses the parity that splits the chosen component. A full twist changes the linking number of the two split components by one up to sign. It leaves their respective linking numbers with the untouched component fixed. The code probes the two consecutive framings if needed and evaluates the unique integer framing with zero linking between the split components. It checks all three pairwise linking numbers directly on the resulting diagram.

Each required endpoint is a split union of three knots. With one variable per meridian and coefficients in the rational-function field, its link exterior has first homology of dimension two. This follows from the splitting spheres or the twisted free-product calculation. We use two finite-field specializations of the Wirtinger Fox matrix as necessary tests. Lower nullity at either specialization excludes both endpoints, because a minor nonzero after specialization remains nonzero generically. Surviving diagrams receive an exact Regina Jones comparison against the three-component unlink and against split KT (both mirror conventions) with two unknots. An equal polynomial would only initiate an actual split or unlink check.

Positive controls are split stevedore plus a kinked unknot and split KT plus a kinked unknot. The first reduces to three crossing-free circles in successful trials. The second recovers a band on the kinked unknot leaving a separate KT and two crossing-free circles. In the stevedore control, `Band([(0,1),(4,2)], [], 1)` gives three unknotted circles by Reidemeister simplification. In the KT control, `Band([(11,2),(11,3)], [], -1)` splits the separate kinked unknot, leaving the original KT summand unchanged. The raw and reduced PDs are in `controls.jsonl`.

## Completed coverage

| Input diagrams and cores | Framing families | Pairwise zero | Fox rank survivors |
|---|---:|---:|---:|
| Twelve original diagrams, at most two crossed arcs | 62,069 | 22,635 | 3,266 |
| Remaining eight original diagrams, at most one crossed arc | 6,872 | 2,879 | 824 |
| Shortest diagram, at most three crossed arcs | 26,080 | 9,165 | 815 |
| Shortest diagram, repeated-face cores with four crossed arcs | 4,880 | 1,508 | 63 |
| Five expanded diagrams, at most two crossed arcs | 31,978 | 11,888 | 1,915 |

The shortest-diagram core-three search includes its core-zero through core-two families. The repeated-face search is disjoint from the face-simple search on that diagram. The eight-diagram remainder and twelve-diagram core-two set partition the twenty original inputs.

**No target family produced either required Jones polynomial.** This excludes both specified one-saddle endpoints within the stated geometry bounds and at every integer framing. It leaves the question of a disjoint disk pair open. The abandoned deeper extensions are outside the counts.

## Replay

Use the packages pinned in [bands/requirements.txt](../../bands/requirements.txt) and run from this directory.

```sh
python search_pair.py --mode controls --max-core 1 > controls.jsonl
{
    python search_pair.py --mode all --max-core 2 --start 0 --stop 8
    python search_pair.py --mode all --max-core 2 --start 11 --stop 13
    python search_pair.py --mode all --max-core 2 --start 16 --stop 18
} > kt-all-core2.jsonl
python search_pair.py --mode all --max-core 1 --skip-completed kt-all-core2.jsonl > kt-all-core1-remainder.jsonl
python search_pair.py --mode shortest --max-core 3 > kt-shortest-core3.jsonl
python search_pair.py --mode variants --max-core 2 --variant-count 5 > kt-expanded-core2.jsonl
python search_pair.py --mode shortest --max-core 4 --repeated-faces > kt-shortest-repeated.jsonl
```

The variant run adds one reverse Reidemeister II move and one reverse Reidemeister I move using a fixed seed. The repeated-face family permits a projected core to revisit a face when its chords in that face have pairwise nonalternating endpoints. All other runs use face-simple paths.
