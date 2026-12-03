# The maximum number of full swap cuts at order eight

**There are at most 25 different full swap cuts in a normalized order-eight history. The bound is attained. Any profile attaining it has complementary ranks and therefore at most 268 stable matchings.** A full cut consists of four incomparable two-man rotations. Its enumeration counts sets of events, so commuting different linear orders of the same set does not create additional cuts.

## Upper bound

Use the [cut lattice](cut-lattice.md) and let P be its poset of join-irreducibles. By the finite distributive-lattice representation theorem its elements correspond to ideals of P. If the cut lattice is nonempty, P has at most twelve elements and width at most two by the rank and disjoint-cover bounds. The empty family of cuts already satisfies the claimed ceiling.

Fix j in P. Let K comprise the elements incomparable with j. If K is nonempty, the two ideals U = ↓j and V = ⋃_{k∈K} ↓k are incomparable: j belongs only to U, whereas every k belongs only to V. Their meet corresponds to intersection. By the four-man shift argument, the head cost rises by at most eight from U∩V to V. In the ideal lattice this interval has rank |V∖U|: add the missing elements in a linear extension. Each cover raises head cost by at least four. It follows that |K| ≤ |V∖U| ≤ 2.

Ideals correspond bijectively to antichains by taking their maximal elements. P has width at most two, so these are the empty antichain, the singletons and the unordered incomparable pairs. The incomparability graph has degree at most two, hence at most |P| edges. There are at most 1+2|P| ≤ 25 cuts.

## Equality

If there are 25 cuts, then |P|=12 and every vertex of the incomparability graph has degree two. Cover P by two chains. Its graph is bipartite between the chains and each component is a cycle. Choose the least vertex x on the first chain in a cycle and let y<z be its two neighbors on the other chain. The other neighbor x' of y lies above x. If x'<z then x<z; if z<x' then y<x'. Each contradicts an edge of the graph, so x' and z are also adjacent. All four vertices now have degree two within this square, which is the entire component.

Elements in different components are comparable. Their order is uniform: along an incomparability edge the two vertices cannot lie on opposite sides of a fixed outside vertex, by transitivity. Connectivity gives uniformity throughout both components. Thus P is an ordinal sum of three components, each consisting of two disjoint two-element chains. Its ideal lattice comprises three 3-by-3 grids joined successively at their common corner cuts.

Every maximal chain of ideals uses twelve covers. Between the first and last cuts the total head-cost increase is at most 48, and each cover costs at least four. Consequently each cover costs exactly four, the first head costs zero and the last head costs 48. The final cut costs eight, using the entire 56-change budget. In an elementary grid square the two upward covers from its bottom advance disjoint sets of men, by the coordinatewise meet. Each advances four men, so their join changes the marked swap on all eight men. The diagonal increases head cost by eight. The four bottom swaps alone cost eight and all lie in the new head. There is no intervening event.

Follow the two main diagonal steps in each of the three grids. These six steps give seven full cuts, with exactly the four swaps of the preceding cut separating consecutive heads. The first head is empty and nothing follows the final cut. Thus a linear extension runs in seven rounds of four independent swaps. Counting the starting assignment, each man and each woman visits eight distinct partners in chronological order, by no return. Men rank these partners from earliest to latest and women from latest to earliest. Their one-based ranks sum to nine for every pair. The [complete order-eight Latin enumeration](latin-half.md) gives the required matching ceiling of 268.

## Attainment and verification

The [finite check](cut-lattice-check.py) constructs the full cuts directly on all [880 recovered swap words](braid-splice-histories.txt), checks intersection and union on their strict heads, and counts matchings via the ideal recurrence. Six words have 25 cuts and 268 matchings. The [recorded counts](cut-lattice-check.txt) include 2,044 incomparable pairs of cuts. Run `python3 cut-lattice-check.py | diff - cut-lattice-check.txt`. The archived complete Latin enumeration supplies the upper bound on stable matchings in the equality case. This sharp 25 is a maximum for full cuts; the unrestricted maximum for stable matchings is still open.

[Lean counting lemma](lean/CutCount.md) verifies the final 25 bound from the size, width and incomparability-degree hypotheses on P. The rotation-cost argument establishing these hypotheses and the equality characterization above are separate from this kernel check. The independent reviewer checked both arguments.
