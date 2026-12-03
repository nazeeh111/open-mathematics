# One old-edge edit suffices in a locally strong exterior

Let v be cubic in a finite loopless subcubic multigraph G, with three
distinct neighbors. Prescribe a star six-edge-coloring of H=G−v. Suppose
the neighbors have pairwise distance at least four in H. Around each
neighbor take the subgraph of edges with at least one endpoint at distance
at most three from it. Assume the given coloring is **strong** on each
of these three subgraphs: distinct edges at line distance one or two
there have different colors. Then G admits a star six-coloring changing
at most one old edge, incident to one of the three neighbors. The bound
is attained even on a tree. All six colors may occur in the local subgraphs.

## The local choice

Call the old incident edges at a neighbor its flanks. At a full site let
their colors be a,b and let F,G record the colors beyond the respective
flanks on edges *other than* the two flanks. Each set lies in the four-name
complement of {a,b}, by strongness, and has size at most two. Pad each
set to size two. If the flanks are parallel, their common far endpoint
causes no difficulty since each actual flank is excluded from both lists.
Missing flanks can be supplied as pendant edges before applying the proof:
choose their colors outside the existing flank and its far palette.
Their addition preserves local strongness, terminal separation, and the
exterior star condition (a new alternating window ending with a dummy
flank would have equal colors at distance two in the local subgraph).
Two new dummy flanks at an isolated site may use any distinct names.
Finally discard the dummy edges.

Without editing, give the spoke any p outside {a,b}. Record the triple
(p,A,D), where A={a,b} and D consists of those flank colors beyond
which p occurs in the corresponding padded list. Alternatively erase a
flank of old color p, give its edge a new color t outside {a,b} and
its far list, and put p on the new spoke. Now A consists of t and the
retained flank color, and D is empty. The old p is absent out to two
levels after the edit, including with parallel flanks. This edit is
proper. No old-only alternating four-edge window can be created: if the
edit lies at an end, the other three edges already have a repeated
color at distance two. If the edit lies internally, its two immediate
neighbors in the window have the same old color. Both contradict local
strongness through level four.

For distinct sites with triples (p,A,D) and (q,B,E), require

* p and q are distinct;
* at least one of q outside A and p outside B holds;
* q is outside D and p is outside E.

These tests suffice. In a window with just one spoke, the other three
edges start at its site. They cannot alternate at an untouched site by
local strongness; a different site's edited flank cannot occur among
them by separation four. At the edited site its spoke color is cleared
through level two. With two consecutive spokes at an end, alternation
would require the preceding spoke color to lie in the next site's D.
With two central spokes the reciprocal flank matches in the second test
are necessary. Reading a square across the center gives the same test.

## Finite existence proof

There are 15 times 6² = 540 padded profiles. Under color permutations
the first site has three representatives: fix its flanks at 0,1 and
its first far list at {2,3}; the second far list intersects the first
in two, one or zero places. The remaining sites each run over all 540
profiles. For each ordered pair of choices at the first two sites the
checker records a bit for each third site with some choice satisfying
both pair tests. Union of these masks tests every third profile. With
edits disallowed the respective counts of failures are 4,865, 2,378,
and 1,716. Allowing the alternative at one site in turn covers every
remaining bit. Since the padded lists include all real far colors,
the certified choices give the claimed coloring. The script also
constructs a coloring on an input graph by testing the allowed edits
and checking the final four-edge constraints. [Python replay](strong_insertion.py)

## Why the edit can be necessary

Take three disjoint rooted trees. On each of the first two use flank
colors 0,1 and put one child edge of color 3 beyond each. On the third
use flanks 2,4 and give both flanks child edges of colors 3,5. These
14 edges are strongly colored. Each terminal by itself accepts every
spoke color outside its flank pair. If the third spoke uses 0 or 1,
reciprocity excludes 2 and 4 at the first two sites, and their own
color-3 continuations exclude 3. Both would need 5. If the third
spoke uses 3 or 5, its own continuations exclude 2 and 4 at the other
sites. Those sites must again use the same remaining name. Recoloring
just the first 0-flank to 2 permits the three spokes 0,5,1.
[Lean certificate](StrongLocal.lean)

In a simple minimum-order counterexample of girth at least six, every
six-coloring of any cubic-vertex deletion must therefore have two
distinct equal-colored old edges separated by one edge within one
of these three four-level neighborhoods. This is a restriction on the
local arrangement even when all six names occur.

Run `python3 strong_insertion.py` and `lean StrongLocal.lean` (Lean
4.33.1). The latter verifies the strong baseline, individual pendants,
failure for every unchanged spoke triple, and the one-edit witness.
Its axiom reports contain only propext. The upper bound uses the written
window argument and the exhaustive Python classification. A separate
Codex reviewer reproduced the three failure counts and checked the
locality argument. Nazeeh Abdul-Hadi specified the conjecture and its
verification criteria. OpenAI Codex developed the proof, classification
and lower-bound certificate. The unrestricted conjecture remains open.
