# Expanding a cubic vertex to a triangle

**Partial result, 2 December 2026.** Let w have three distinct neighbors in a loopless subcubic multigraph. Replace w by a triangle and attach its former neighbors to distinct vertices of the triangle. Any star five-edge-coloring before the expansion extends to a star six-edge-coloring after it, allowing the three spokes to change. The construction also works from a star six-edge-coloring if one color is absent from the three spokes and from all first and second exterior edges on walks starting at the three neighbors after w is deleted.

Consequently, if a minimum-order counterexample contains a triangle with three distinct exterior neighbors and one spoke at each vertex, its contraction must have star chromatic index exactly six. Moreover every star six-coloring of that contraction must use all six colors in the stated neighborhood. Contraction preserves subcubicity and looplessness here, so minimality supplies a six-coloring. The [open problem](https://lefttosolve.com/p/opg-star-chromatic-index-of-cubic-graphs) and [Halin-graph paper](https://doi.org/10.3934/math.2026124) leave the general case open. [Strong colorings of full truncations](https://arxiv.org/abs/2610.41950) concern a different coloring condition and simultaneous expansions. No priority claim is made here.

## Boundary data

Number the spokes by their old colors 0,1,2. Let vᵢ be the new triangle vertex, xᵢ its exterior neighbor, and Fᵢ the set of at most two colors on remaining edges incident to xᵢ. Reserve color 5 for the construction. Write hᵢ for the color on the triangle edge opposite vᵢ. A flank color t in Fᵢ is active if an exterior path starting at xᵢ has consecutive colors t,i. Only 3 and 4 can be active. Indeed if t=j is another spoke color, following that path after the old spokes j,i gives a forbidden four-edge path or cycle. The first flank cannot lead straight to xⱼ because of properness at xⱼ. All subsequent references to fresh color 5 need its absence only in the specified neighborhood.

## Two constructions

Give all spokes color 5 and choose three distinct triangle colors from the old five. The color of the edge joining vᵢ and vⱼ must avoid Fᵢ∪Fⱼ. These conditions suffice. Any new alternating window with two fresh spokes either crosses the triangle edge between them and continues on an exterior flank, or crosses an exterior edge between terminals and continues on a triangle edge. Each coincidence is excluded at the common terminal. When color 5 occurs far away, an exterior four-edge window ending at a fresh spoke would need another 5 on the second exterior edge, also excluded.

Alternatively, keep spoke k at its old color k and give the other two spokes i,j color 5. Choose h=hₖ outside Fᵢ∪Fⱼ. For the remaining two triangle edges choose **different** old colors avoiding

- k and h,
- every color on a direct exterior edge xᵢxⱼ, and
- the active colors at xₖ if h differs from k, or all of Fₖ if h=k.

To verify this rule, the two fresh spokes can alternate across their joining triangle edge or across a direct exterior edge; the first two choices above and the exclusion at h handle both possibilities. An alternating window using only old colors and meeting the triangle must reach the exterior through the retained spoke. With one triangle edge it requires an active flank. With two triangle edges it requires h=k and a matching flank at xₖ. Windows using no triangle edge either lie in the exterior or terminate at a spoke. The old spoke was already valid and the fresh spokes cannot be the two ends of an alternating four-edge path. These checks include four-cycles when the endpoints close.

If there are parallel exterior edges joining two terminals, both their flank sets consist exactly of these two colors. Choose k to be either of these terminals. Its own spoke color is absent at the other terminal, so neither flank is active. The other two terminals have no direct edge, because one already has its two flanks. The second construction succeeds: any permitted h leaves at least two choices after the exclusions, including when h=k.

Hence consider at most one direct edge between each pair of terminals. Two observations simplify the choices. If k has no active flank, it suffices to take h different from k when possible: at most k, h and the direct-edge color are then banned. If only h=k is available, the two opposite flank sets have a four-color union and must be disjoint, so there is no direct edge and at most three colors are banned. If k has at most one active flank and its opposite terminals are nonadjacent, the construction likewise bans at most three colors.

## Why the two constructions cover all cases

The three lists for the all-fresh construction are nonempty. By Hall's theorem, if two lists have a union of size one then the flank sets are A,B,B with A and B disjoint two-element sets. Indeed the two corresponding four-color flank unions coincide and each consists of a disjoint pair. If all three lists have union of size at most two, at least three colors belong to every pairwise flank union. They each occur in at least two flank sets and exhaust the six available incidences. Thus the flank sets are the three distinct pairs of a three-color set X. These are the only failures.

In the A,B,B case, if a B-terminal has at most one active flank, retain that spoke. Its opposite terminals have disjoint flanks and are nonadjacent. Otherwise B consists of the two possible active colors 3,4. The A-terminal has no active flank and can be retained.

For the three pairs of X, if X contains at least two spoke colors, retain the terminal whose flank pair consists of two spoke colors. It has no active flank. Otherwise X consists of one spoke color, say 0, and the two extras 3,4. Then F₀={3,4}, since F₀ cannot contain 0. Terminals 1 and 2 each have at most one active flank. Retain either whose opposite pair is nonadjacent, if possible. In the remaining case x₀ is adjacent to both x₁ and x₂. At either of these last two terminals its extra-colored flank leads to x₀, where the only exterior colors are 3 and 4. This flank cannot continue in its terminal's own spoke color. Both terminals have no active flank. This proves the reduction.

## Six-color obstruction with fixed exterior

There is a simple bridgeless cubic colored graph of order 124 in which expanding one vertex defeats every fixed-exterior extension, even if all three spoke colors can change. At each terminal i the flanks have colors 3 and 4. The color-3 branch continues in i, making 3 active. At the three remaining branch slots put arms that forbid each alternative spoke color outside {3,4,i}: the arm beyond a flank t has colors r,t and would give the alternating path r,t,r,t. Together with properness this pins the spoke color to i.

Each triangle edge must then use either an extra color or its opposite spoke color. Two opposite-spoke assignments already give an alternating four-edge path across the triangle between the two spokes. Color 3 is excluded everywhere by activity. Without an opposite-spoke assignment there are only two colors left for three triangle edges. With one such assignment at i, the two other triangle edges must avoid both 3 and 4, since an exterior flank followed by spoke i and two triangle edges could alternate. Only color 5 remains for both. Thus this particular six-coloring cannot be extended with its exterior held fixed.

The [fixture](triangle_fixture.py) completes four copies of the rooted construction to a simple cubic graph. It checks bridgelessness by deleting each edge in turn, tests all 46,656 six-edge assignments after expansion, and verifies a global six-coloring of the 126-vertex output after relabeling one arm and its copies. This example certifies failure of fixed-exterior extension. The original conjecture requires an obstruction to every global six-coloring.

## Replay and scope

Run `python3 triangle_boundary.py`, `python3 triangle_fixture.py`, and `lean TrianglePorts.lean` in this folder. The boundary enumeration handles 1,297 of the 1,331 flank triples with three fresh spokes and checks 188 remaining cases including possible parallel exterior links. [Lean 4.19.0](TrianglePorts.lean) verifies the boundary-table assertion by compiled Boolean reduction, reporting Lean.ofReduceBool. The translation of graph windows to this assertion and the local five-color hypothesis are proved above. A separate Codex reviewer checked the triangle-window cases, Hall classification and fixed-exterior fixture. There is no Lean proof of the universal theorem here.

Nazeeh Abdul-Hadi specified the exact conjecture, source checks, verification requirements and publication conditions. OpenAI Codex developed the reduction, built the cubic witness and performed the mathematical and computational reviews.
