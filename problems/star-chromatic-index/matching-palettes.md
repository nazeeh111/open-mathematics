# Separating the matching colors from the cycle colors

**Partial result, 2 December 2026.** Choose a perfect matching of a cubic graph. Reserve k of six colors for this matching and the other 6−k for its complementary cycles. Even if the matching can be chosen freely, no fixed split works for all connected bridgeless cubic graphs.

| Graph | All feasible splits (matching + complement) |
| --- | --- |
| Petersen | 1+5 |
| Complete bipartite graph K₃,₃ | 2+4, 3+3 |
| Their connected two-edge sum specified below | 1+5, 2+4 |

The general six-color problem was still listed as open at the status check. The [seven-color proof](https://arxiv.org/abs/1011.3376) uses a matching and its complement. [Lužar, Mockovčiaková and Soták](https://arxiv.org/abs/1709.03293) describe a sufficient three-plus-three condition using matching edges colored differently at distance at most two. The [January 2026 paper](https://doi.org/10.3934/math.2026124) treats cubic Halin graphs. No claim of priority is made for these calculations. [Problem listing](https://lefttosolve.com/p/opg-star-chromatic-index-of-cubic-graphs)

## Exact extension test

Fix a perfect matching M in a loopless cubic multigraph and a proper star coloring of the complement F. Make a simple auxiliary graph whose vertices are the matching edges. For each F-edge xy with incident matching edges m and n distinct, join m to n if an F-edge of the color of xy occurs at the opposite end of m or at the opposite end of n. Then the allowed disjoint-palette extensions are exactly the proper vertex colorings of this auxiliary graph with the matching palette.

Indeed, if m and n have the same color, the indicated four edges alternate along a path or four-cycle. For example, order them as the far F-edge, m, xy, n. Properness of the F-coloring keeps the far edge from returning immediately to x or meeting y. Its free endpoint may coincide with the far endpoint of n, yielding the four-cycle. Conversely, a forbidden mixed two-colored window must alternate matching and F-edges by disjointness and properness. Its two matching edges are distinct and its middle F-edge supplies precisely this adjacency. Parallel copies remain distinct throughout. In particular if a matching edge and a parallel F-edge form a two-cycle, this alone supplies no constraint. The criterion leaves the choice of matching and cycle coloring free.

## Petersen graph

Use indices modulo five, outer edges joining i to i+1, inner edges joining i to i+2 on a separate copy, and matching spokes between equal indices. Every perfect matching is equivalent to these spokes. Its number of spokes must be odd. Three would leave two indices adjacent on both cycles, which is impossible. With one spoke the four remaining vertices on each cycle form a path with a unique perfect matching. Rotation exchanges the five one-spoke possibilities. To see that they are in the same orbit as the five spokes, label outer vertices in order 12,34,15,23,45 and the corresponding inner vertices 35,25,24,14,13. Adjacency means disjoint two-element sets. Interchanging symbols 1 and 2 maps the five spokes to a one-spoke matching.

Each complementary pentagon needs four colors. With three colors a proper coloring has multiplicities 2,2,1 and deleting the singleton leaves a bichromatic four-edge path. Thus k is at most two. For k=1 give outer edge (i,i+1) and inner edge (i+2,i+4) the same color i. Their index sets are disjoint, so the extension test allows all spokes to take the sixth color.

For k=2 enumerate four-color words on the two pentagons. Each has exactly one repeated color, on two nonincident edges. Up to a common color renaming there are five outer words, and each allows 120 labeled inner words before checking the spokes. The minority bit on the five spokes, up to rotation, reflection and bit exchange, has index set empty, {0}, {0,1}, or {0,2}. If equally colored outer and inner edges share index s and their respective other indices are u,v, then the spoke at s must differ from each of the spokes at u and v by the extension test. Each of the four patterns rejects all 600 pairs. The [enumeration](matching_palettes.py) implements these tests. The [Lean proof](Spokes.lean) checks the incompatible cycle and corner conditions for arbitrary words without normalizing either palette.

## Complete bipartite graph

All perfect matchings of K₃,₃ are equivalent by relabeling one vertex part. Contract the diagonal matching. The six remaining edges form a doubled triangle. With one matching color, any two distinct remaining edges touching the same contracted vertex must differ. If their ends coincide before contraction, this follows by properness. Otherwise the matching edge between their ends and a second matching edge complete a forbidden window, as in the extension test. Every two edges of the doubled triangle share a vertex. Five complementary colors cannot suffice. The complementary six-cycle also requires at least three colors, since two would alternate. In row-major order of the bipartite adjacency matrix, the words 023214351 and 034315452 give respectively a 2+4 and a 3+3 witness with the diagonal matching.

## Joining the examples

The disjoint union excludes every single global split, though each component individually takes six colors. To test whether joining the incompatible instances keeps that obstruction, remove one edge of each and join the two pairs of exposed endpoints across the cut. Explicit 1+5 and 2+4 witnesses on the same matching of this connected sum appear in the replay. The 3+3 split still fails. Every perfect matching uses zero or two edges across the cut by parity on the ten-vertex Petersen side. Restore the deleted Petersen edge to the local matching exactly when two cut edges were used. The resulting Petersen matching leaves two five-cycles, and at least one survives the deletion intact. This also rules out every split with fewer than three complement colors.

Run `python3 matching_palettes.py` for the table calculation and direct witness checks. Run `lean Spokes.lean` with Lean 4.19.0 for the finite Petersen incompatibility. Its reported dependencies are propext, Classical.choice, Lean.ofReduceBool and Quot.sound. The equivalence between corner constraints and graph windows, and the matching symmetry, are proved above in ordinary mathematics. Independent Codex enumeration of all six matchings on each original graph checked all 120 Petersen and 45 K₃,₃ distinct four-edge sets. A connected cubic graph might still admit some split chosen specifically for it whenever it has a perfect matching. The unrestricted subcubic multigraph conjecture remains open.

Nazeeh Abdul-Hadi specified the exact conjecture, verification criteria and publication conditions. OpenAI Codex developed the auxiliary graph test, computed the split classifications, verified the witnesses and conducted the independent review.
