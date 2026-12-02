# Refining a proper three-edge-coloring can require seven colors

**Partial result, 2 December 2026.** A proof strategy for the six-color conjecture is to choose a proper three-edge-coloring of a cubic graph (a Tait coloring) and subdivide its color classes. Even with free choice of the Tait coloring and the sizes of the subdivisions, this strategy fails on a simple cubic graph with ten vertices. Its minimum number of colors under this restriction is seven. It admits an unrestricted star five-edge-coloring. The full conjecture remains open in the [problem listing](https://lefttosolve.com/p/opg-star-chromatic-index-of-cubic-graphs). The [seven-color theorem](https://arxiv.org/abs/1011.3376) and the [Halin-graph result](https://doi.org/10.3934/math.2026124) give the literature context. We make no priority claim.

## Graph and witnesses

Write ij for the unordered edge between vertices i and j. The edge order for all three words below is

```
38 34 37 09 14 06 67 17 89 26 45 05 25 19 28
```

Each vertex from 0 through 9 occurs three times. No edge repeats. A refinement assigns each new color to one original class, so each original class has its own palette. The word `012002011121022` gives a Tait coloring. The star coloring `035105244354265` refines it using palettes {0,1,2}, {3,4}, {5,6}. The unrestricted star coloring `012001034443223` uses five colors. Both witnesses are checked by the four-edge subset predicate in [pilot.py](pilot.py).

## Lower bound across every Tait coloring

In any Tait coloring each class is a perfect matching with five edges. The union of two classes partitions into alternating even cycles. Their half-lengths sum to five, so one cycle has odd half-length. Simplicity excludes a two-cycle, hence this half-length is at least three. If one class uses a single shade, two consecutive edges of the partner class around this cycle must have different shades. Otherwise these two edges and the next and intervening monochromatic edges give an alternating four-edge path. The partner shades must therefore properly color an odd cycle. Applying this argument to each partner requires at least 1+3+3 colors.

It remains to rule out two shades for every class. Enumerate proper base-color words in edge order, introducing names in order of first appearance and rejecting incident equal names. This yields exactly the two rows below. For each row fix one bit per class to zero on its first edge by swapping shade names. Enumerate the twelve remaining bits. For each alternating base-color window on a simple four-edge path or four-cycle, reject the assignment exactly when both pairs of opposite bits agree. Every other window already has three base colors.

| Base word | Assignments tested | Valid refinements |
| --- | ---: | ---: |
| 012002011121022 | 4096 | 0 |
| 012022102001211 | 4096 | 0 |

With six or fewer shades and no singleton, the three disjoint palettes must each have size two. This exhausts the lower bound and the seven-color witness attains it. Thus even on a Tait-colorable simple cubic graph a successful general construction must allow colors that cannot all be grouped into three matchings.

## Reproduction and scope

Run `python3 tait_check.py` from this folder. A separate Codex reviewer enumerated vertex walks on the supplied graph, obtaining 114 distinct four-edge sets and 30 relevant sets for each base coloring. The reviewer checked all 32,768 bit assignments per row without symmetry breaking, both displayed witnesses and the odd-cycle argument.

Lean 4.19.0 checks `lean TaitObstruction.lean`. Its theorem quantifies over all base and shade assignments, derives the path constraints from the explicit endpoint array, and rules out a binary refinement by bit-vector decision. The generator uses the Python enumeration to select a sufficient collection of windows. Lean checks each selected window against the graph and proves the contradiction for an arbitrary proper base coloring. Replay the selection with `python3 make_tait_lean.py | cmp - TaitObstruction.lean`. The Lean axiom report lists propext, Classical.choice, Lean.ofReduceBool and Quot.sound. The decision procedure uses compiled Boolean reduction. The unequal-palette lower bound uses the odd-cycle proof above. The Python subset verifier checks the witnesses. The universal multigraph theorem remains outside this verification.

Nazeeh Abdul-Hadi selected the exact conjecture, evidence requirements and verification target. OpenAI Codex developed the refinement test, found the fixture, implemented the certificates and conducted the independent computational review.
