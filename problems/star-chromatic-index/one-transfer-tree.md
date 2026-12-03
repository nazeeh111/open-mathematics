# Reattaching a forest with one transfer per terminal

Suppose a vertex set induces a forest in a finite loopless subcubic multigraph.
Each outside terminal has one cut edge and distinct terminals have distance at
least six in the exterior. Assume a proper star six-coloring of the exterior
with one common color σ absent within line distance three of every terminal's
incident exterior edges. Then the forest can be restored with six colors.

For a nontrivial tree component strongly color its interior edges and all
its cut edges (temporarily ending in leaves) with the five names other than
σ. Root the augmented tree and assign child edges distinct colors outside
the preceding parent's palette. At each terminal i let Aᵢ be its original
outside flank palette. Once its cut color pᵢ is chosen, transfer every
occurrence of pᵢ on the first two exterior edge levels to σ. This clears
pᵢ there. The vacancy guard and separation guarantee validity in the
exterior by the [local transfer lemma](separated-attachments.md): supports
at different sites have line distance at least three and miss each other's
guards. The final nonblank flank colors are a subset of Aᵢ.

When two cut edges at the same inside leaf x have colors p,q, interchange
them if necessary so their colors do not each occur on the other's exterior
flanks. Both orders fail exactly when the two outside flank sets both equal
{p,q}. Such a pair is called exceptional below. Swapping preserves
strongness in the augmented tree. For a tree of order two or three there
are at most two such pairs to consider before swapping. A common random
permutation of the five names makes a given pair exceptional with probability
at most 1/10. Some permutation thus allows swaps alone.

For each exceptional leaf x in a larger tree, let z be its interior neighbor
and c the color of xz. Cyclically order the **interior** neighbors of each
such z and let w follow x. There are at least two. Change one pendant at x
to the color d of zw. This color lies outside {p,q} by old strongness, so
the two exterior terminals cannot have reciprocal flank matches. Also c is
absent from both outside flank sets at x. No two exceptional leaves x,w
designate one another: this could occur only at an interior-degree-two z
whose two neighbors are both leaves, making the whole component have order
three.

Here is the four-edge check. A window heading out into two exterior edge
levels from a cut cannot repeat that cut color there. Separation excludes
passing from one terminal to another through a short exterior segment.
Two central cuts meeting at one inside end cannot alternate by the
nonreciprocity check. In the augmented tree, any new alternating window
would have to begin at a modified pendant. Its only continuation to length
four is d,c,d,c through x,z,w. The last color is excluded by old strongness
unless it too is a modified pendant; this would be a reciprocal designation.

It remains to check a window with an exterior flank at one end and a cut
followed by two edges of the augmented tree. To alternate, the cut color
must repeat across an interior edge (the case of consecutive cuts directed
outwards was already excluded by clearance). Two unchanged edges cannot
give that repetition, by strongness before modifying exceptional leaves.
If the entering cut was modified, the interior edge must be xz, whose
color c is absent on its exterior flanks. If only the final pendant was
modified, its new color across xz is that of the interior edge zw, distinct
from all cut colors at z. Indeed z cannot itself be an exceptional leaf.
This also checks squares. Properness holds throughout since d differs from
the incoming and retained colors at x.

For an isolated inside vertex with three cuts, trim each list of five
nonblank names outside its own flank pair to three. The [(3,3,3) choice
lemma](six-color-insertion.md) supplies three distinct nonreciprocal choices.
For one or two cuts use dummy sites and discard their spokes. Apply the
same exterior transfers. Different components share only the exterior,
where the supports have the stated separation.

Run `python3 leaf_transfers.py` for a fixture forcing three exceptional
pairs at one parent. The checker inspects every incident pair, simple
four-edge path and square after the transfers. A separate Codex reviewer
checked the modified-pendant cases and the small trees. This forest
construction is a written proof; the existing Lean gluing theorem with
disjoint flank palettes has a stronger hypothesis.
