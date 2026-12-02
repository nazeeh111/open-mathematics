# A perfect matching suffices as a hypothesis for the universal bound

**Reduction, 2 December 2026.** The following three coloring assertions are equivalent for finite loopless multigraphs.

1. Every subcubic multigraph has a star six-edge-coloring.
2. Every connected cubic multigraph with a perfect matching has a star six-edge-coloring.
3. The bound holds for every connected bridgeless cubic multigraph and every connected cubic multigraph with exactly one bridge whose deletion has the following three-vertex component: a triangle with the edge opposite the bridge attachment doubled.

Here a star coloring is proper and forbids bichromatic simple four-edge paths and four-cycles. Two parallel edges can form a two-cycle. A proof for the perfect-matching family can choose its perfect matching and can use the same colors on the matching and its complement. In particular the [obstruction to a fixed split of the palette](matching-palettes.md) does not close this route.

The [problem listing](https://lefttosolve.com/p/opg-star-chromatic-index-of-cubic-graphs) still showed the open exact multigraph statement before this check. The [original seven-color proof](https://arxiv.org/abs/1011.3376) handles bridges with a seventh color and uses a perfect matching after reductions. [Lužar, Mockovčiaková and Soták](https://arxiv.org/abs/1709.03293) use bridge blocks for the seven-list-color bound. The following argument works with the ordinary six-color palette. No priority claim is made.

## Proof

The first assertion implies the second by restriction. The second implies the third since a connected cubic multigraph with at most one bridge has a perfect matching. Petersen's matching theorem in fact covers up to two bridges. [Gawrychowski and Wasylkiewicz, ESA 2024](https://doi.org/10.4230/LIPIcs.ESA.2024.59)

Assume the third assertion. Work on one connected component G of the input. Remove every bridge. In each resulting component B, retain a separate pendant copy of every deleted bridge that had an endpoint there. We first color each B with its pendant copies. If B consists of one vertex the augmented graph is a star on at most three edges, which we color distinctly.

Every edge left in a nonsingleton B belongs to a cycle entirely in B, with a parallel pair counting as a cycle here. Thus B is connected and bridgeless with all degrees two or three. Each pendant copy attaches to its own degree-two vertex. Let d count **all** degree-two vertices of B, including vertices without pendant copies.

- If d is zero, B is a bridgeless cubic graph.
- If d is at least two, add a cycle on d fresh vertices and join each to a different degree-two vertex of B. For d=2 use two parallel cycle edges. The result is cubic and loopless. Its old edges and its added cycle edges are on cycles. Each attachment edge is on a cycle using another attachment, a path in B and a path in the new cycle. Hence the result is bridgeless. Restrict its assumed coloring to B and those attachment edges that represent the required pendants. Their fresh endpoints are distinct.
- If d is one, join the degree-two vertex to a fresh triangle by a single edge and double the opposite edge of the triangle. All vertices now have degree three. Only the joining edge is a bridge. The graph belongs to the one-bridge family in assertion 3. Restrict the coloring to B and, if needed, the joining edge as its pendant copy.

To reassemble G, root the tree of bridge components and successively attach a child. Permute its coloring so the two pendant copies of the joining edge agree, and the other colors at the child endpoint avoid the at most two other colors at the parent endpoint. After matching the bridge color, there are five colors available for this permutation. Replace the two pendant edges by the bridge. A bichromatic four-edge path containing the bridge internally would need equal flanking colors. A path ending there has the colors of a path ending at the old pendant edge. A cycle cannot use the bridge. This argument also applies when one or both components consist of a single original vertex. Each join leaves the other pendants available for the next step. This proves the first assertion. [Bridge gluing proof](bridges.md)

The one-port case explains a limitation of the embedding argument. Every vertex of B except its unique degree-two vertex is already saturated. Any cubic loopless supergraph containing B therefore has exactly one edge leaving B, and that edge is a bridge. Eliminating the one-bridge family would need an additional coloring argument. For simple input a simple completion can be kept by replacing the added two-cycle in the d=2 case with a diamond attached at its two degree-two vertices, and using a copy of K₄ with one subdivided edge as the d=1 attachment. These variants do not remove parallel edges already present in an input.

## Lean verification

[CubicCompletion.lean](CubicCompletion.lean) gives a kernel-checked equivalence between the full subcubic assertion and its restriction to cubic loopless multigraphs. It uses a separate construction: take two copies of the graph and match corresponding unused incidences, adding as many parallel edges at a vertex as its degree deficit requires. Every vertex in the result has degree three. Restriction to the first copy preserves properness and each required four-edge window.

In the Lean representation each vertex has three numbered incidence slots. A reciprocal partial pairing sends each occupied slot to its mate at a different vertex. Each pair is one edge, so parallel copies keep separate identities. Every finite loopless subcubic multigraph admits this representation by numbering incident edges independently at each vertex. A color assignment is constant on each occupied pair, and arbitrary values at unused slots are immaterial. Four-edge windows have four distinct initial vertices and either a new last vertex or a return to the first. Under properness their two-color obstruction is exactly alternation.

Run `lean CubicCompletion.lean` with Lean 4.19.0. The equivalence reports only propext and Quot.sound. It uses no native decision procedure, placeholder, or unproved problem-specific axiom. The identification with the board's separate graph API and the stronger reduction to assertion 3 are mathematical arguments here. The formal equivalence does not supply a coloring for the remaining cubic graphs.

## Finite replay

Run `python3 completion_check.py` to check zero-, one-, two- and three-port constructions, deleting each edge individually to test for bridges. The script also checks a ten-vertex cubic graph that has no perfect matching: attach three copies of the three-vertex component above to a common center. The three odd shores would force all three bridges into a perfect matching. The supplied five-color witness passes the independent four-edge-subset predicate. This example illustrates why a proof for cubic graphs with a perfect matching needs the bridge reduction to cover arbitrary cubic inputs.

Nazeeh Abdul-Hadi specified the target and the requirements for verification and attribution. OpenAI Codex assembled the reduction, formalized the cubic completion and implemented the replay. Independent Codex review checked the bridge-component restrictions, the one-port obstruction and the distinction between finding a matching and constructing a star coloring. The universal six-color conjecture remains open.
