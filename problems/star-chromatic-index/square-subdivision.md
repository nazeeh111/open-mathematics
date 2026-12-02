# Subdividing one triangle edge costs at most two spoke changes

**Partial theorem, 2 December 2026.** Take an induced triangle in a star six-edge-colored loopless subcubic multigraph. Its three internal edges are single and each vertex has at most one exterior spoke. Subdivide any one triangle edge once. There is a star six-edge-coloring of the resulting square that preserves **every exterior edge** and changes at most two of the three spoke colors. Two changes can be necessary. The three exterior attachment vertices may coincide and the loopless subcubic exterior may have parallel edges.

Consequently a minimum-order counterexample to the universal conjecture has no four-cycle containing a degree-two vertex. This leaves open, in particular, the general four-spoke square. The [problem board](https://lefttosolve.com/p/opg-star-chromatic-index-of-cubic-graphs) continued to list the exact multigraph statement as open. Related structural work includes [Lei, Shi and Song](https://arxiv.org/abs/1701.04105). The [2026 cubic Halin paper](https://doi.org/10.3934/math.2026124) treats a restricted family. No priority is asserted here.

## Local data

Name the triangle vertices 0,1,2 and subdivide 20. In the new square the vertices have cyclic order 0,1,2,3. Denote the spoke at i by its color pᵢ and its exterior end by xᵢ. The exterior E consists of the graph after all spokes and rim edges have been removed, ignoring the isolated old rim vertices. We first assume three spokes. At xᵢ record the set Fᵢ of incident exterior colors. Let Aᵢ consist of t in Fᵢ for which an exterior walk starting at xᵢ has consecutive edge colors t,pᵢ. Such a walk cannot immediately return by a parallel edge since pᵢ is absent at xᵢ. For each pair of different exterior ends record the set of colors of direct exterior edges between them.

For given spoke colors s and a candidate rim word, first check properness and all four-edge windows in the core (rim plus spokes, with actual identifications of exterior ends). Suppose the exterior with the spokes as pendant edges also satisfies the star condition. All remaining windows involve a rim edge and an exterior edge. The table lists the four possible shapes up to reversal. R denotes a rim edge, S a spoke and E an exterior edge. Inspect at port i a first rim edge of color t and, in the same direction, the next rim edge.

| Window | Condition excluding alternation |
|---|---|
| E E S R | t must avoid active flanks at i for sᵢ. |
| E S R R | If t belongs to Fᵢ, the next rim edge must differ from sᵢ. |
| E S R S | If the first rim edge leads to a port with the same spoke color, t must avoid Fᵢ. |
| R S E S | t must avoid colors on direct exterior links to terminals whose spokes have color sᵢ. |

These conditions are necessary as well. The vertices internal to the rim and the exterior are disjoint. A flank leading directly to the terminal of the final equal-colored spoke, or a first rim edge leading directly to the port of that spoke in the last row, closes a four-cycle. Coincident exterior ends must carry different spoke colors by properness. These observations ensure the listed exclusions have valid simple paths or four-cycles as witnesses.

## Colors guaranteed to be available

A replacement color at i is safe on a pendant if it is absent from the incident exterior edges, the old spokes at that terminal, and every second **exterior** edge reached after a flank. In particular the new active set at that port is empty. New color choices must be proper jointly at coincident ends, which is checked on the core. Every four-edge path in E with pendant spokes that contains one changed spoke would need its color on the second exterior edge. A path with two pendant ends also requires such a continuation at each end. Thus changes drawn from these alternatives preserve star coloring on E with the pendants. Unchanged pendants inherit that property from the original triangle.

Here is the bound used to enumerate alternatives without guessing the rest of E. Let Kᵢ be the colors of known direct exterior links at xᵢ. Delete from the six candidates all flank colors, all old spoke colors at xᵢ, and every color occurring after a known direct link at its far end in E. Call the remaining set Cᵢ. There are at most 2(|Fᵢ|−|Kᵢ|) second-edge occurrences beyond the other flanks. Of these, at least |Aᵢ−Kᵢ| carry the old spoke color, already removed from Cᵢ. Hence at least

**max(0, |Cᵢ| − 2(|Fᵢ|−|Kᵢ|) + |Aᵢ−Kᵢ|)**

members of Cᵢ are safe alternatives. For a direct link of color t from xᵢ to xⱼ, membership of t in Aᵢ is equivalent to membership of pᵢ in Fⱼ. This uses only edges of E after the link. A continuation along a spoke at xⱼ is handled separately by the last window test using its final color.

## Finite verification of the upper bound

The [exhaustive verifier](square_ports.py) implements the preceding definitions using only Python's standard library and the existing path enumerator. Run `python3 square_ports.py`. Its loops perform the following exhaustive checks.

1. Enumerate terminal identifications and old spoke colors up to renaming. Reversal exchanges ports 0 and 2. At each exterior vertex enumerate all flank sets avoiding its spoke colors, with size at most three minus its number of spokes. Enumerate every subset as a possible active set. Identified terminals have the same flank set.
2. Reject boundary data incompatible with the triangle even without direct-link constraints. Test the square with retained spokes against every possible link simultaneously. Success here works for every realizable subset of those links.
3. In the remaining cases enumerate actual link sets. A direct-link color is shared by the incident flank sets and obeys the activity equivalence at every spoke at either exterior vertex. A color appears at most once at each exterior vertex. Reject cases where the triangle has no admissible word. Test the square again with the actual links.
4. For each remaining case, test **every** subset of the guaranteed size from each Cᵢ as the available alternatives. On every combination the verifier finds a square word using old or available spoke colors and changing at most two spokes. A real exterior contains one of the enumerated subsets. Its safe alternatives have empty active sets, so the successful word gives a coloring of the entire graph.

For three distinct terminals the nontrivial rows are:

| Old spoke word | Profiles with actual links needing repair | Alternative-set triples checked |
|---|---:|---:|
| 012 | 192 | 3,414 |
| 001 | 18 | 162 |
| 011 | 18 | 162 |
| 010 | 552 | 9,096 |

For old word 000 and for all permitted repeated-terminal patterns, the square can retain its spoke colors. Overall, 780 cases require a change in the retained-spoke test and all 12,834 alternative-set checks succeed. The boundary enumeration may include profiles never realized by any graph.

If a spoke is absent, attach a temporary leaf to the corresponding triangle vertex. Give its edge a color absent from the three rim edges and the other at most two current spokes. No incident edge or second edge after a flank at this vertex has the chosen color, so this addition is star. Repeat for each missing spoke, apply the theorem, and discard the temporary edges.

To obtain the counterexample restriction, take a degree-two vertex on a four-cycle. A chord gives a [diamond](common-neighbors.md), and a repeated rim edge is already excluded by the [short doubled-cycle reduction](short-doubled-cycles.md). Otherwise suppress the degree-two vertex to get a triangle in a strictly smaller loopless subcubic graph. Minimality provides a coloring and the theorem restores the square.

## Sharpness and formal scope

[SquareSubdivision.lean](SquareSubdivision.lean) describes an exterior by a literal edge/color list. Its triangle rim has colors 1,5,4 and its original spokes are 0,0,1. The **only** spoke tuple admitting a restoration on this exterior is 5,0,0, realized by rim colors 2,1,2,3. This proves that two spoke changes are necessary in general.

Run `lean SquareSubdivision.lean` with Lean 4.19.0. Lean checks the four mixed window shapes and both witnesses using kernel reduction. The uniqueness proof checks all spoke/rim tuples by compiled Boolean reduction. The general extension theorem relies on the mathematical reduction and the full Python enumeration. Its end-to-end Lean formalization remains open.

## Four exterior spokes

For a genuine four-spoke square, suppose the exterior ends are distinct and there is no exterior edge between opposite terminals. Cap the exterior by adding edges x₀x₂ and x₁x₃. If the capped graph admits a star **five**-coloring, then the full graph admits a star six-coloring. Give spokes 0 and 2 the fresh sixth color and spokes 1 and 3 the old color p of x₁x₃. Use the other four colors on the rim. At ports 1 and 3 exclude active flanks for p. Their active sets are disjoint. If t is active at one end and occurs at the other, the cap and those exterior edges already form a forbidden alternating path or four-cycle. Each allowed set has size at least two, and they cannot be the same two-element set. Choose distinct pairs from them, one per port, placing the common color opposite if they intersect. The rim is proper and uses at least three colors. A mixed alternating window through a single old spoke would need an active flank. A fresh spoke cannot alternate with a second fresh spoke across one edge, since opposite terminals are nonadjacent both inside and outside. The same nonadjacency excludes a window using two p-spokes. Exterior paths ending at an old p-spoke stay safe when the old p-cap is split into pendants. Its two-colored cap path only shortens, and a parallel two-cycle cannot arise here.

Six prescribed colors on the cap can defeat this particular restoration even with arbitrary spoke changes. In the [connected replay](square_caps.py), guards on each terminal force its spoke to color 0. The exterior flank sets alternate between {1,3} and {4,5}. Any square edge of a flank color completes an alternating four-edge window using its two spokes. Color 0 violates properness. Every rim edge would therefore need color 2. Both compressed caps of color 0 pass, and the expanded graph takes six after exterior recoloring.

Nazeeh Abdul-Hadi specified the conjecture, scope, sources and verification requirements. OpenAI Codex developed the reductions and fixtures, implemented the finite checks and independently reviewed the window cases and direct-link counting. The universal six-color conjecture remains open.
