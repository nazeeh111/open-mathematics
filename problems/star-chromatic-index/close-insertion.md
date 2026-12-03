# Restoring a cubic vertex from a prescribed five-coloring

Let the finite loopless multigraph G have maximum degree three. Delete a cubic
vertex v with three distinct neighbors X,Y,Z, and call the resulting graph H.
Distances below are in H, with infinity allowed. Suppose H has a prescribed
proper star edge coloring from five old colors. Then each of the following holds.

1. If the terminals have pairwise distance at least four, v can be restored
   with six colors, changing at most three old edges, all at the first or
   second edge level from a terminal.
2. The same conclusion holds in a simple graph of girth at least five if every
   pentagon containing v uses the same pair of spokes (including zero pentagons).
3. At pairwise distance at least six, two old-edge changes suffice and two can
   be necessary. Even in a tree, permitting changes to *all* first-level edges
   can be insufficient.

In particular, in a simple graph of girth at least six, any cubic-vertex
deletion that leaves a five-colorable exterior certifies six colors for G.
Here and throughout, “five-colorable” refers to a star edge coloring. The
hypothesis on the exterior is essential to the argument. In a minimum-order
counterexample, every deletion meeting assertion 1 or 2 must therefore
have star chromatic index exactly six: minimality gives the upper bound and
reinsertion excludes five. The general six-color conjecture remains open.

## Two extension rules

A flank is an old edge at a terminal. At each site record its two flank colors
and, for each flank, the palette at its other end. Complete the latter to a
triple of old colors containing its flank. A site of smaller degree may be
padded with fictitious flanks with distinct first colors and arbitrary far
triples. The tests only forbid extra choices after padding. With parallel
flanks each far triple may record the other parallel edge as well.

**Retain one flank per site.** At site i keep a flank of color tᵢ, change the
other flank (if real) to the fresh color 5, and select an old spoke color pᵢ
outside the retained far triple. Require the three spoke colors to be distinct,
and forbid tᵢ=pⱼ and tⱼ=pᵢ simultaneously. Properness follows locally.
For a four-edge path or square avoiding the fresh color, a single spoke must
end the path at v. Alternation would repeat its color beyond the retained
flank. The same obstruction applies with two spokes at one end of a path.
With two central spokes, including on a square read across v, alternation
would require the forbidden reciprocal equality. Old-only windows avoiding 5
inherit the old coloring. A bichromatic window using 5 would need two changed
flanks separated by exactly one edge. At separation four even their far ends
cannot be adjacent in H, and no new spoke joins their endpoints.

**Transfer at one site.** Write i for the edited site, j for the untouched
old-color site and k for the fresh-spoke site. Choose distinct old spoke
colors c,d outside the flank pairs of both i and j, with d absent from both
far triples at j. Recolor every second-level edge of color c at i to 5
(at most two edges, one per flank). Use spoke colors c,d,5 respectively.
It suffices that all three pairwise distances are at least three and that
i and k have distance at least four. In H the changes split a single old
color class, preserving properness and the star condition by projection.
At every site its spoke color is absent on both old edge levels after the
transfer. In particular an edited edge cannot touch a neighbor of k.
This rules out alternation along a single spoke or two end spokes. For two
central spokes, the colors c,d avoid the opposite site's flanks, and no
edited edge touches a terminal other than possibly i (at i its flanks
avoid c). Thus 5 occurs on no flank. This excludes every reciprocal pair.

## Checking the local alternatives

Number old colors 0 through 4. A sorted pair of flank colors and two
independent choices of a far triple give 10 × 6² = 360 possible sites.
The verifier [pentagon_insert.py](pentagon_insert.py) constructs these
objects and computes the six orbits of the first site under all 120 color
permutations. The other two sites range over the full list. For fixed
choices at X and Y it records the admissible sites Z as a 360-bit integer.
Bitwise union implements existence of at least one compatible choice, and
comparison with the all-ones integer tests every third site. The empty
cross-edge matching checks assertion 1. This computation checks local lists
regardless of whether they can occur in a common graph.

For assertion 2, designate the common terminal pair X,Y. Girth implies
distance at least three for X,Y and at least four for all other pairs.
The two far-end sets at X and Y are disjoint. Cross edges between them form
a matching since two sharing an endpoint would give a four-cycle through X
or Y. Include all seven possible matchings, assigning to each cross edge
a color in the intersection of the corresponding far lists. If both its
endpoint flanks are erased, alternation through them needs the cross-edge
color to recur on a remaining flank or spoke at X or Y. Permit that erasure
when the color differs from all four such colors. This exhausts the possible
new two-5 windows. The transfer rule restricts the edited and fresh sites
to pairs guaranteed to be at distance four. After immediate transfers at
the first pair, 1,733,760 nonempty-matching cases remained in the replay.
All passed; eight would have been missed by forbidding every linked erasure.

The construction can also restore several pairwise nonadjacent deleted
centers. Apply assertion 1 or its matching variant within each group of three
distinct terminals, requiring distance at least six between terminals of
different groups in the common exterior. Edits from different groups cannot
be incident or separated by one exterior edge, since each lies at most two
edge levels from its own terminal. A four-edge window using a spoke at a
center cannot reach a changed edge from another group: that would join two
terminals of different groups by at most five exterior edges, or pass through
a second center. Passing through a second center itself requires traversing
the distance between two terminal groups. In an old-only window a new
alternation would have two edited edges in opposite positions, separated
by one edge, so these edits must belong to the same group.

## A sharp two-edit bound at separation six

Pad first palettes Aᵢ to size two as above. For p outside Aᵢ let wᵢ(p) count
the distinct second-level edges of old color p. Each weight is at most two
and the sum at a site is at most four. If wᵢ(p)=0, use p at i. At another
site j choose q outside Aⱼ, different from p. When p belongs to Aⱼ choose
q outside Aᵢ ∪ Aⱼ, possible since the union has at most four colors. There
is no reciprocal pair. Transfer all copies counted by wⱼ(q) to 5.

Otherwise every site has at least two missing first colors of weight one.
Two first palettes Aᵢ,Aⱼ intersect since three disjoint pairs cannot fit in
five colors. At i choose a weight-one p outside Aⱼ, possible since at most
one of its eligible colors lies in Aⱼ. At j choose a weight-one q different
from p. Transfer the counted copies at both sites to 5. In either case use
5 on the remaining spoke. No edited edges at different sites can meet or
have a common adjacent edge in H, since this would give a terminal path of
length at most five. Edits at a single site split a single color class. No
edited edge touches a terminal, so an intervening new spoke cannot link two
edits. The fresh spoke has no old 5 within its first two levels. The same
one-spoke, end-spoke and reciprocal checks above finish the proof.

For sharpness take three disjoint copies of this rooted eight-edge tree.
At the root grow two flanks colored 0 and 1. From the far end of 0 grow
two disjoint length-two paths colored (2,0) and (3,0). From the far end
of 1 grow one such path colored (4,1). This is a proper star coloring:
each two-color subgraph has components of length at most three. In an
unchanged branch, 0 and 1 conflict at the root, and 2,3,4 each complete
an alternating four-edge path with the new spoke. Only 5 works there,
so at least two branches must change. A larger 54-edge example also rules
out every repair confined to the first flanks, even allowing any of six
colors there. [locked_insertion.py](locked_insertion.py) generates both
graphs, enumerates all locally admissible patterns, and rechecks explicit
successful two-edit extensions by traversing paths and cycles. The 54-edge
example also has a short final obstruction. On one branch the locally
admissible (first flank, second flank, spoke) triples are
(0,1,4), (0,1,5), (0,5,1), (0,5,4), (5,1,0), (5,1,4).
For a spoke in {0,1,5} the flanks carry the other two members of this set.
Any two such distinct spokes therefore give a bichromatic four-edge path
across the center. At most one spoke can come from that set and at most
one can have color 4, leaving the third spoke without a color.

## Reproduction and scope

Run from this directory with Python 3.10 or newer:

```sh
python3 pentagon_insert.py
python3 close_insertion.py
python3 locked_insertion.py
```

[close_insertion.py](close_insertion.py) independently checks the separated
first-flank rule on profiles with distinct far ends after excluding mutual
returns of the two flank colors, exercises actual insertions
and tests a weaker first-flank obstruction. No finite graph census or
extension obstruction here certifies a counterexample to six colors.
On 3 December 2026 the [problem listing](https://lefttosolve.com/p/opg-star-chromatic-index-of-cubic-graphs)
still marked the question open. The [2026 Halin-graph paper](https://doi.org/10.3934/math.2026124)
treats restricted families. A search for the general multigraph statement
found no published resolution.

The Lean 4.33.1 replay command is `lean NearInsertion.lean`.
[NearInsertion.lean](NearInsertion.lean) states the finite alternative
`arbitrary_profiles`: given any three of the 360 sorted profiles, one
common permutation of the five names makes the retain or transfer
test succeed. Lean 4.33.1 completed the file, including 2,160 pruned rows
and 360 orbit checks, by kernel reduction. The axiom audit for this
theorem lists only propext, Classical.choice and Quot.sound. The file
contains no proof placeholders. The matching extension, graph-to-profile construction,
window arguments and edit bounds are written proofs with Python checks.
The Lean statements in this folder do not assert the universal conjecture.

A separate Codex reviewer checked the extension rules, the distance
calculations and the sharp bounds. The reviewer identified a scope
clarification in the 270-profile auxiliary check; the main 360-profile
test includes parallel flanks. The concrete parallel-edge replay also
includes one terminal of degree one and an isolated terminal.

Nazeeh Abdul-Hadi specified the exact multigraph objective, certification
standard, and publication criteria. OpenAI Codex developed these partial
arguments, generated the checkers, and used separate agent sessions for
local classification, obstruction examples, and formal verification.
