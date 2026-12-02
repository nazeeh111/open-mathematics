# Two common-neighbor reductions

**Partial theorem, 2 December 2026.** In a minimum-order counterexample to the star six-edge-coloring conjecture, adjacent vertices have at most one common neighbor and any two vertices have at most two common neighbors. Common neighbors here are distinct vertices. The exterior may contain parallel edges. Both reductions use a star six-edge-coloring of a strictly smaller graph; neither needs a five-color hypothesis.

The [problem listing](https://lefttosolve.com/p/opg-star-chromatic-index-of-cubic-graphs) and [2026 Halin paper](https://doi.org/10.3934/math.2026124) leave the universal case open. Literature searches found the [seven-color bound](https://arxiv.org/abs/1011.3376) and prior [critical subcubic multigraph results](https://arxiv.org/abs/1701.04105). No priority is asserted.

## Adjacent vertices with two common neighbors

The four vertices form a diamond. Write a,b for the two degree-two vertices of the diamond and c,d for its adjacent degree-three vertices. If ab also exists this component is K₄ and six different colors suffice. Otherwise there is room for at most one exterior attachment at each of a,b. Replace these attachments by pendant edges at the exterior ends and delete the diamond. Given a star six-coloring of the smaller graph we can keep even the two pendant colors p,q when restoring the diamond. An absent attachment can be simulated by a fresh exterior leaf and then dropped. The graph with the simulated pendants is strictly smaller whenever at least one actual attachment exists. An isolated diamond takes five distinct colors.

At each terminal forbid its other incident colors, at most two. At a coincident exterior terminal include the other pendant color among them. We arrange that neither new edge at a or b uses any color forbidden there. If p=q, choose both port pairs from the five other colors. Each port allows at least three of these, so one can choose pairs with a single common color: select a common element and one distinct additional color on each side. Place the repeat on opposite rim edges and use a fourth color at cd. With p different from q first try the same construction using only the other four colors. Each allowed set has size at least two. Two pairs with a single common element are available unless the allowed sets are disjoint or are the same two-element set. This follows directly by fixing a two-element set on one side when the other has size at least three.

For disjoint sets, use the four different rim colors and p on cd. For identical two-element sets, rename p,q to 0,1, the common allowed set to {2,3}, and the two forbidden flank colors to 4,5. In the order ac,ad,bc,bd,cd use 1,2,3,0,4. This coloring with both pendant stubs is proper. Only 0 and 1 repeat, and their four edges form two separate two-edge paths. Coincident terminals cannot give this last case since their forbidden sets include the other stub color. In the disjoint case only p repeats on the diamond with pendant stubs. In the single-common-element construction the rim has three colors, and any repeated stub color occurs only on the two stubs, and a,b are nonadjacent. An alternating four-edge window in the diamond with its pendants cannot contain both pendant edges of the same color: they would have to be the two ends, where alternation requires different colors.

For crossing windows, a flank of the same color as a rim edge at its terminal is excluded. This rules out an alternating path entering or leaving the exterior at a single stub. Two crossings with an exterior edge between them also require a matching flank. If exterior ends coincide, a window through both stubs and two rim edges requires a rim color equal to the other stub color, which the forbidden sets exclude. Exterior-only windows with stubs were already checked on the smaller graph. Thus every diamond can be restored. The earlier [two-edge-cut reduction](two-edge-cut.md) also handles many diamonds by capping a shore; this construction keeps the pendant colors.

## Two vertices with three common neighbors

The two hubs have all their incident edges in the copy of K₂,₃. Its other three vertices are the ports v₀,v₁,v₂. An edge between ports gives a diamond, already handled. If a port has no exterior spoke, add a temporary leaf as its outside neighbor. Replace the five vertices by a single vertex w with three individually identified spokes to the exterior ends x₀,x₁,x₂. These ends may coincide; the compressed graph stays loopless and has maximum degree three. Even with three temporary leaves it has fewer vertices than the original graph. Take a star six-coloring by minimality and name the spoke colors 0,1,2.

Let Fᵢ be the set of exterior flank colors at xᵢ after w is deleted. These sets agree for coincident ends. Each excludes all spokes incident to its terminal and has size at most three minus their number. The combination j in Fᵢ and i in Fⱼ for distinct i,j is impossible. At different ends it gives an alternating four-edge path or cycle through w; at equal ends it violates properness. Call a flank t active at i if an exterior path from xᵢ begins with t,i. A spoke color j in Fᵢ cannot be active: prepending the old spokes j,i gives a forbidden four-edge window. The flank cannot terminate at xⱼ because of properness at xⱼ.

### A finite test with the original spokes

Use a six-digit word in port order, listing each port's edges to the first and second hub. Include the three spokes and their actual endpoint identifications when checking properness and internal four-edge windows. For an internal edge at port i with color t in Fᵢ require both that t is inactive and that the incident hub has no edge of color i. The first rule handles one internal edge, a spoke and two exterior edges. The second handles two internal edges, a spoke and an exterior edge. A mixed window with two spokes separated by a single exterior edge could alternate only if both spokes had the same color. Windows involving two consecutive spokes at a coincident endpoint and two internal edges are included in the internal check. With no internal edges, the windows lie in the exterior with the spokes split away from w: a window using two such spokes at its ends would already have been a path or cycle in the compressed graph. At coincident ends an exterior two-edge path returning to its start would repeat a vertex and cannot occur in a simple window.

For the finite test it is enough to treat only the old spoke colors in Fᵢ as definitely inactive. The following counts use labeled colors and the three endpoint patterns up to reindexing the ports.

| Exterior ends | Admissible flank triples | Internal witness words used |
| --- | ---: | ---: |
| Three distinct | 2,970 | 34 |
| Two coincide | 71 | 15 |
| All coincide | 1 | 1 |

The words cover all triples except those with three identical two-color flank sets containing only colors outside {0,1,2}. [HubPorts.lean](HubPorts.lean) contains the certificates and enumerates the flank triples. It independently checks properness and the size of each two-color component on the core graph. For a proper coloring, a connected two-color component of four or more edges contains a simple four-edge path or four-cycle. Parallel two-cycles are allowed. The [Python replay](hub_boundary.py) constructs the same certificates using path and cycle constraints.

### The exceptional flank triple

Rename the common pair to {3,4}. The exterior ends must be distinct by the degree bound. If any one flank is inactive, take it to be color 4 at port 0. With the original spokes the word 452051 works. Here the only use of a flank color is 4 at port 0, and its hub has no color 0.

Otherwise both flanks are active at every port. At a given terminal there are at most four choices for a second exterior edge after the two flanks. Two of these choices already carry the old spoke color, one on each branch. Among the other three colors outside {3,4} at least one therefore occurs on neither branch as a second edge. Use such a color for the new spoke. It has no active flank and is legal by itself: a newly alternating path ending at that spoke would need a second exterior edge of its color.

Make this choice independently at all three terminals. They have no direct exterior edges between them, since a flank leading to another terminal could not continue there in the old spoke color. A path through two new pendant spokes and two exterior edges cannot alternate because both exterior edges have flank colors and the spokes avoid {3,4}. Hence the choices need not be distinct. By permuting ports and renaming colors outside {3,4}, every resulting equality pattern is represented below.

| New spokes | Word in port order |
| --- | --- |
| 000 | 122435 |
| 001 | 122354 |
| 012 | 132405 |

Each word satisfies the internal check. Whenever an internal color belongs to {3,4}, the corresponding spoke color is absent at its hub and the flank is inactive. The earlier mixed-window checks apply, and the absence of a direct exterior link excludes the extra case created by equal spokes. This completes the extension. Dropping temporary leaves recovers a coloring of the requested graph.

## Verification and scope

Run `python3 hub_boundary.py` and `lean HubPorts.lean` with Lean 4.19.0. The ordinary table uses compiled Boolean reduction (Lean.ofReduceBool); the four exceptional certificates were checked by kernel reduction and report no axioms. Lean verifies the finite boundary and core-color statements. The graph reduction, the interpretation of mixed windows and the missing-spoke construction are justified above. Independent Codex review tested the diamond argument, the exceptional spoke choices and the endpoint identifications. The general case still includes simple cubic graphs of girth at least five.

Nazeeh Abdul-Hadi specified the conjecture, multigraph scope and verification and publication requirements. OpenAI Codex developed the reductions, generated the color certificates and conducted the independent checks.
