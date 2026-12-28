# Prescribed pairs in corner assignments

The [paper](../prescribed-corners.pdf) and [standalone source](../prescribed-corners.tex) prove two extension results for a five-connected sphere triangulation. Each ordinary site receives two faces with distinct local labels. Consecutive faces must have different labels, and each label occurs fewer than half as many times as the site's full degree.

- At one exceptional site off the root face, one can choose a consecutive pair. A single specified face can instead be required when its partner is unrestricted.
- At exceptional sites at distance at least three from the root face and at least five from one another, every consecutive pair can be specified simultaneously. The icosahedron example shows why a root distance of two does not suffice.

A short assignment gives a dual cycle. The geometric test in Section 4 adds conditions for a tetrahedralization with prescribed end faces. Theorem 6.3 concerns separate restrictions on which faces may occupy two slots at each site. Proposition 6.1 treats the rings without those restrictions. The general geometric problem remains open.

## Reproduce the checks

Use Python 3.10 or newer, with assertions enabled, from this directory. The scripts use only the standard library, read no external data and make no network requests. The reported sample counts were checked with CPython 3.14.7.

```sh
python3 -B verify_separated.py
python3 -B check_regions.py
python3 -B heptagonal.py
python3 -B tubeproof.py
python3 -B check_rings.py
```

A failed assertion stops a check. The programs reject optimized Python modes that disable assertions. Coordinates, face lists, slot rules and random seeds are in the sources.

## What is checked

- [verify_separated.py](verify_separated.py) verifies the icosahedron's supports, stacking point, blocked gap, assignment witness, failed prescription and four feasible alternatives. All 5,767,168 single-face Hall inequalities on this graph pass with minimum slack zero, minimizing the local contributions over the allowed labels separately for each request set.
- On nine rings of width ten, the code checks both distance thresholds with all 360 triples of spokes, then 36 pairs with a label used four times at the bottom cap. On the subdivided sphere of 1,082 sites and 2,160 triangles it checks six short assignments at four exceptional sites. It recovers vertex links, excludes separating three- and four-cycles, and checks the assigned incidences, labels and pairs.
- [check_regions.py](check_regions.py) floods triangles across edges absent from each plane graph. It checks the regional bounds independently of the matching code for 1,800 sets of requests on the same 92-site input, including every full remaining request set and four sampled subsets per triple. It uses the smallest possible contribution of each ordinary site. The 3,557 marked regions include 964 with multiple boundary walks and 881 with multiple marks. The regional inequality is tight in 1,432 cases.
- [heptagonal.py](heptagonal.py) checks the 16 rational sites and stacking point in Section 5, all facet supports, all 34 permitted gap repairs and a full marked order for each of the seven spokes at site 15. In order from site 8 through site 14 the cell counts are 30, 30, 30, 27, 30, 27 and 27.
- [tubeproof.py](tubeproof.py) verifies all possible bottom spokes for widths 3 through 13 and ring counts 3, 4, 5, 8 and 11, giving 440 all-consecutive assignments and dual Hamilton cycles. Separately it checks the octagonal slot tables for every ring count 3 through 43. It verifies incidence, balance, the two alternating matchings on each component, and the availability of a candidate neighboring face with the opposite gap excluded. The coordinate tests are separate.
- [check_rings.py](check_rings.py) constructs the following exact marked orders, with the prescribed bottom pair. The flat models have quadrilateral facets. The twisted models use the distinct coordinates with epsilon equal to 1/100000. Their listed orders use the first alternating matching. The final column uses the unrestricted all-consecutive construction in both models.

| Rings | Flat cells | Twisted cells | Omitted faces before exchanges | Unrestricted cone cells |
|---:|---:|---:|---:|---:|
| 3 | 48 | 50 | 3 | 47 |
| 11 | 176 | 212 | 37 | 175 |
| 19 | 304 | 360 | 57 | 303 |

The program also verifies the three intersection formulas for each flat model and constructs both alternating choices on the unique nontrivial slot cycle for each listed size. The second choices give 48, 176 and 303 cells in the flat models, and 52, 209 and 356 in the twisted models.

[mesh.py](mesh.py) is the common geometric checker. It removes mutual gaps, recovers the cycle, checks disjoint exchanges and builds the cell order. It verifies positive volumes, full volume against the starting cone, boundary supports, all vertex uses, both marked ends and every successive triangular contact. It checks every pair of tetrahedra for intersection exactly in the hull of the common vertices. A supporting plane may separate them immediately. For remaining pairs it clips each edge against the other tetrahedron in both directions using integer comparisons. The ring tests include examples of valid and invalid intersections.

No optimality of the listed lengths is claimed. The assignment checks on the large subdivision do not supply a geometric realization.

Nazeeh Abdul-Hadi designed and developed the research framework, selected the problem and directed the investigation. OpenAI Codex contributed the arguments, implementations, manuscript and checks.
