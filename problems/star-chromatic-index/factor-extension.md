# Extending a precolored cycle factor

**Partial result, 2 December 2026.** Fix a perfect matching M of a loopless cubic multigraph and a star coloring of its complementary cycle factor F. For k=3 and k=4, the worst possible number of colors needed to extend a prescribed k-coloring of F is exactly **k+5**, even when matching edges may reuse any old color. Both lower bounds occur in simple connected ten-vertex graphs that admit unrestricted six-colorings. On the Petersen graph any star four-coloring of the two complementary pentagons can be repaired for six colors in at most three single-edge changes within the four-color palette. Three changes are sometimes necessary.

The [perfect-matching reduction](cubic-completion.md) makes the choice of a cycle coloring consequential for the full conjecture. The [problem listing](https://lefttosolve.com/p/opg-star-chromatic-index-of-cubic-graphs) still shows the universal problem open. The [original seven-color proof](https://arxiv.org/abs/1011.3376) uses a matching conflict graph and Brooks's theorem. The [recent Halin result](https://doi.org/10.3934/math.2026124) addresses a restricted family. No priority claim is made here.

## All constraints on the matching

Start each matching edge with the full palette. Remove the colors on incident cycle edges. For each simple four-edge path or four-cycle, record the two equalities that would make its colors alternate. Substitute all known colors. A false equality makes the window harmless. Otherwise the surviving restrictions are as follows.

- With one matching edge, exclude its fixed opposite color if the other opposite pair agrees.
- Two matching edges in opposite positions must be colored differently if the two cycle colors agree.
- Two matching edges in positions one and four, with intervening cycle colors a,b in that order, cannot receive the ordered pair b,a.

No matching can occupy adjacent positions or three positions. This exhausts the windows; the fixed cycle coloring already satisfies the remaining ones. Thus these unary restrictions, inequalities and ordered-pair bans are necessary and sufficient for an extension. Parallel edges are kept separate when generating paths and cycles. With at most two candidates left per matching edge, the resulting instance is a 2-SAT problem: each forbidden assignment to two edges gives a clause excluding that pair of choices. The [replay](factor_extension.py) includes a Petersen assignment that passes the unary and inequality tests and fails an ordered-pair ban.

For the upper bound, contract each matching edge to one vertex, discard loops and keep one edge per distinct adjacent pair. The resulting simple graph has maximum degree at most four. Color it greedily with five fresh colors and use these colors on M. Every required inequality is across an edge of this graph. Every ordered-pair ban and unary ban from F involves old colors. This gives k+5. Brooks's theorem gives k+4 if the contraction has no K₅ component. A K₅ component exhausts all four cycle incidences at each of its five matching edges. Consequently in a connected input it can occur only at order ten. The initial k+5 bound holds for any k.

## Two sharp precolorings

For three colors use the following cycle edges in order with word 0011011222. Pair consecutive vertices starting at 0 for the perfect matching, giving 01, 23, 45, 67, 89.

```
02 14 06 18 35 27 39 46 58 79
```

For four colors use the Petersen graph with outer edges uᵢuᵢ₊₁, inner edges vᵢvᵢ₊₂, and spokes uᵢvᵢ in index order modulo five. The two cycle words are 01023 and 00123.

In both cases substituting the words gives every old color as a unary ban on every matching edge, and gives all ten pairwise inequalities on the five matching edges. Therefore five distinct fresh colors are necessary, and assigning them is sufficient. The [Lean proof](FactorExtension.lean) derives each ban from an explicit incidence or four-edge window in the given graph. It proves impossibility for a seven-color total palette in the first case and an eight-color total palette in the second, with the named cycle colors held fixed. Renaming colors covers any palette of the same size or smaller.

Global witnesses in the same edge orders (cycle edges first, matching edges last) are 001101123442535 for the first graph and 010232301142344 for Petersen. The latter uses just five colors. The replay checks these witnesses and both upper extensions by counting colors on four-edge subsets.

## Single-edge repairs on Petersen

Each pentagon uses all four colors and admits 120 labeled star words. Up to simultaneous palette renaming the two pentagons admit 600 pairs of words. Exactly 230 pairs extend to six colors on the whole graph, including 20 that already extend to five. To measure repair cost, use all 14,400 labeled pairs as vertices and join two when they differ on exactly one cycle edge. Breadth-first search from the six-extendible pairs gives the exact distances below.

| Minimum changes | Labeled pairs |
|---:|---:|
| 0 | 5,520 |
| 1 | 3,840 |
| 2 | 4,080 |
| 3 | 960 |

The nine-color fixture has distance two. Change the outer word from 01023 to 01323 and then 01321, leaving the inner word 00123. The final spoke word 34554 gives a six-coloring. The replay checks this extension and verifies that every intermediate cycle word is legal. An independent enumeration reproduced all four distance counts.

## A periodic Hamiltonian construction can also require seven

If all cycles of F have length divisible by three, color each with the repeated word 012 in a cyclic orientation. In this construction no matching edge can reuse a cycle color. Indeed, suppose its endpoints u,v both miss a candidate color b. Orient each cycle so colors increase modulo three, and use a superscript + for successor. The path from u⁺⁺ through u⁺,u,v to v⁺ would alternate b,b−1,b,b−1. If u and v lie on the same cycle they have the same phase in the pattern. Their distinct successors have equal phase and u⁺⁺ has the third phase, so all five vertices are distinct. On different cycles distinctness follows immediately. Contraction cannot have a K₅ component: its ten original vertices would form a union of whole cycles of F, of order divisible by three. Hence four fresh matching colors suffice.

To see sharpness, take a 12-cycle with cyclic vertex labels **ABCDACYXYDBX**, joining equal labels by matching edges. Number the positions 1 through 12. The following paths force all four matching edges A,B,C,D to have different colors. Each path uses matching edges in positions one and three and equally colored cycle edges in positions two and four.

| Pair | Vertex sequence |
|---|---|
| AB | 5,1,2,11,10 |
| BC | 11,2,3,6,5 |
| CD | 6,3,4,10,9 |
| DA | 10,4,5,1,2 |
| AC | 1,5,6,3,2 |
| DB | 4,10,11,2,1 |

The same obstruction persists at every order 12+6r for r≥0: insert 6r successive vertices between positions 6 and 7 and match the first three vertices of each inserted sextet to the last three in order. The graph stays simple, cubic and Hamiltonian. No listed path uses the replaced edge, and all six periodic color equalities survive. On the original 12 vertices the replay checks an unrestricted five-color witness.

## Verification scope

Run `python3 factor_extension.py`, `python3 make_factor_lean.py | cmp - FactorExtension.lean` and `lean FactorExtension.lean` (Lean 4.19.0). Both fixed-precoloring lower bounds report only propext and Quot.sound. The general projection, upper bounds and periodic family are proved above in ordinary mathematics. The Petersen repair radius was checked computationally. These results leave open whether every graph in the perfect-matching reduction admits a choice of cycle coloring that extends to six.

Nazeeh Abdul-Hadi specified the exact conjecture, evidence requirements and publication conditions. OpenAI Codex developed the constraints, constructed the examples and formal certificates, and independently reviewed the enumerations. The paper and portfolio publication condition for resolving the universal conjecture remains unmet.
