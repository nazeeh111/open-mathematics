# Forest attachment with independent local vacancies

Let an induced forest S in a finite loopless subcubic multigraph have just one
cut edge at each exterior terminal. Distinct terminals have distance at least
six in the exterior H. Fix a star six-coloring of H. At each terminal x
assume some color b(x) is absent within line distance three of its incident
exterior edges. Then the forest can be restored with at most one local
color-class transfer per terminal. The names b(x) can be chosen independently.

If cut color p is assigned, transfer p to b(x) through line radius one of
the terminal's old incident edges. With old flank set A the new flank set
is A if p is absent and (A minus p) union {b(x)} otherwise. The spoke color
is cleared from both old levels. Within two line steps of a changed edge
its new color was absent. Different supports have line distance at least
three, so applying the transfers sequentially preserves the required
vacancy at each step and the star condition. A site with p=b(x) needs
no edits. This uses the [transfer lemma](separated-attachments.md).

Strongly color each forest component with its cut edges represented as
pendants, subject to one additional rule: two cut colors at the same
interior vertex must not both occur on the other's new exterior flanks.
This suffices. A window entirely on the inside with pendant end edges is
already checked. Across a cut, a repetition two positions away on the
exterior side is excluded by clearance. A repetition across an interior
forest edge is excluded by strongness. Two central cuts at one inside
vertex would require the forbidden reciprocal matches. Separation rules
out a short excursion through the exterior connecting different terminals.
These checks include squares and distinguish parallel old edge IDs.

Here is how to choose the strong coloring. Root a nontrivial component.
At a nonroot vertex the color of its incoming edge is already fixed.
Its child-edge colors must be distinct and outside the preceding
parent's palette Q. There are at least three available names D.
A pair of cut children fails to admit any nonreciprocal ordered assignment
from D exactly when D has size three and equals A union {b} at both sites.
Indeed if every ordered pair fails, every q in D must occur on the new
flanks of either site for every p different from q in D. Thus D is contained
in both triples. Conversely, when the triples equal D, assigning p makes
the remaining two names the flank palette. Consequently each interior
child with two cuts forbids at most one specific three-color parent palette.

At a nonroot with two cut children that forbidden palette has been
avoided already. Otherwise at most one cut child is present, so there is
no reciprocal test at the current vertex. With two outgoing edges there
are at least three possible resulting palettes and at most two forbidden
by interior children. With fewer outgoing edges the palette has size at
most two and no child can forbid it. Induction now extends the coloring.
At a root with at most one cut there are at most three bans and at least
twenty possible three-sets if the root has degree three. At a root with
two cuts, first choose a nonreciprocal pair from all six names. If there
is an interior child, its cut-parent palette can be completed four ways
and it bans at most one. At an isolated root with three cuts, each list
outside its own original flanks has size at least four. Use the [(3,3,3)
choice lemma](six-color-insertion.md) on trimmed lists: none of those
choices changes a first flank. This completes the proof.

**Consequence for a potential counterexample.** Let a simple minimum-order
counterexample have a cubic vertex v and girth at least 2R+12, for integer
R≥1. In every six-coloring of G−v there is an outward path from v to depth
R such that at each of its R nonroot vertices the next four edge levels
in its descendant subtree collectively contain all six colors.

Indeed the ball through depth R+4 is a tree (a collision gives a cycle of
length at most 2R+9). Starting with S={v}, stop each outward branch as
soon as its next four levels omit a name; otherwise include the boundary
vertex in S and continue. If there were no path as asserted, all branches
would stop by depth R, including any terminating without further edges.
Then S has diameter at most 2R−2. Distinct cut terminals cannot coincide
or have an exterior path of length at most five, since closing it through
S gives a cycle of length at most 2R+5. The radius-three guards in the
exterior see only the forward edges in the examined tree ball. Each
therefore has its own vacancy. The forest attachment theorem gives a
contradiction. In particular sites at depths 1,5,9,... on this one path
witness all six colors in pairwise edge-disjoint sets of four levels.

Run `python3 independent_blanks.py`. It checks the local classification
on all 3,600 ordered padded decorations for a fixed D (nine failures)
and constructs a coloring with six different forced local vacancies on
one forest boundary. Each output is checked against the graph's incidence
pairs, simple four-edge paths and squares. A separate Codex session
reviewed the induction and the interaction of transfers. The forest
theorem and its consequence are written proofs; Lean covers the transfer
and list lemmas used here. Nazeeh Abdul-Hadi specified the problem and
verification criteria. OpenAI Codex developed the arguments and checker.
