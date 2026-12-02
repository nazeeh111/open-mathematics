# Can a doubled edge be restored while preserving the exterior coloring?

**Checkpoint, 2 December 2026.** A direct induction could suppress a pair of parallel edges, color the smaller graph, and restore the pair. This note identifies exactly when the deleted edge's color can be kept on both replacement stubs. It also gives a tree coloring for which allowing arbitrary stub colors still fails. The expanded graph itself has a verified six-coloring.

## The boundary test

Take a star six-edge-coloring of a loopless subcubic graph and an edge xy that is the sole edge between its endpoints. Replace it by xu, two parallel uv edges, and vy with fresh vertices u,v. Write s for the original color and B for all other colors incident to x or y. If both stubs retain s, extension exists **if and only if B has at most three elements**.

Indeed, each parallel color must differ from s and its mate by properness. It must differ from every color t in B. Otherwise a t-colored boundary edge followed by a stub, this parallel edge and the other stub gives a simple alternating four-edge path. The assumption on xy ensures that the remote endpoint of the boundary edge differs from the opposite boundary vertex. There are exactly five colors other than s, so necessity follows.

Conversely choose any two distinct colors outside B and s. A simple four-edge path or four-cycle using a parallel edge can use only one copy. If that edge is internal, both adjacent edges are stubs, and the fourth edge has a boundary color different from the parallel color. If it is terminal, the next two edges are a stub and a boundary edge, again giving different colors in the first and third positions. A path using a stub and no parallel edge must terminate at its new endpoint. Replace its stub by xy. If the opposite old vertex did not occur earlier, this gives a base path. If it was the starting vertex, this gives a base four-cycle. In either case the base coloring suffices. If the opposite vertex was internal to the preceding three-edge segment, alternation would give it an incident edge of color s, conflicting with xy in the base coloring. The unused exterior retains its original constraints. This proves sufficiency.

## A fixed exterior that defeats every choice of stub colors

Start with xy of color 0. At x attach two edges of colors 1 and 2. At the far end of the 1-edge attach two disjoint two-edge arms with color sequences (3,1) and (4,1). At the far end of the 2-edge attach an arm (5,2). At y attach a disjoint copy, exchanging colors 1 with 3 and 2 with 4. All arm endpoints and interior vertices are fresh. The base is an 18-vertex tree. Its displayed coloring passes the direct path checker.

On deleting xy the new stub at x cannot use 1 or 2 by properness. Color 3 would give the path colored 3,1,3,1 along the first arm. Colors 4 and 5 fail by the other arms. Thus the stub must use 0. The color permutation gives the same conclusion at y. Now B consists of 1,2,3,4, leaving only color 5 for both parallel edges. This contradicts properness.

Relabel the entire y-side by the same involution. Both ends now see colors 1 and 2. The two stubs may take 0 and the parallel edges 3 and 4. This supplies a coloring of the entire expanded graph and shows exactly where the fixed-exterior approach lost the freedom it needed.

## Verification and scope

Run `python3 port-check.py` in this directory. The single diagnostic tests the base witness, all 1,296 assignments to the four replacement edges, and the recolored global witness. A separate Codex reviewer reconstructed the graph, checked both forced stubs independently, and obtained zero extensions. Lean 4.19.0 checks `lean Port.lean` for the final finite palette implication with standard axiom propext. The traversal argument, arm construction and full extension equivalence are given above in ordinary mathematics. The Lean file does not formalize them.

This tests preservation of a particular exterior. An induction proving the conjecture could choose a different coloring of the smaller graph or recolor part of its exterior. The example supplies no corresponding obstruction to those possibilities. Related local extension attempts appear in the [campaign research log](https://github.com/vibemathing/problem-opg-37271-star-chromatic-index-cubic/issues/6). No priority or external validation is claimed. Nazeeh Abdul-Hadi specified the conjecture, verification criteria and request for a further attempt. Codex developed the construction, implemented the checks and performed the independent computational review.
