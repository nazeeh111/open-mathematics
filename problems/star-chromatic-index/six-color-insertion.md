# Inserting a cubic vertex into an exterior colored with six colors

**Partial results, 3 December 2026.** Let G be a finite loopless subcubic
multigraph, v a cubic vertex with three distinct neighbors, and H=G−v.
Fix a proper star edge coloring of H using names 0 through 5. Write
“site” for a neighbor of v and “flank” for an old edge at that neighbor.
An old edge has level one plus the minimum distance from the site to its
endpoints in H. Distances between sites are also measured in H.

**Two-edit theorem.** Suppose the sites are pairwise at distance at least
six. At each site assume there is a color absent through edge level four.
Each site can have a different absent color. Then G has a six-coloring
obtained by changing at most two old edges, both within the first two
levels of the sites. Two changes can be necessary even on a tree using
all six names and having no common absent color across the three sites.

**Proof.** At site i pad its flank palette to a two-set Aᵢ, avoiding its
local absent color bᵢ. For p outside Aᵢ, count the distinct second-level
edges colored p in wᵢ(p). These weights are at most two, sum to at most
four, and one is zero. To assign spoke color p, change the counted edges
to bᵢ. If p=bᵢ the count is zero. This clears p from the first two levels
without altering the flank palette.

For choices pᵢ distinct at the three sites, forbid reciprocal pairs
pᵢ∈Aⱼ and pⱼ∈Aᵢ. After making the transfers, no single spoke or pair of
end spokes can alternate to length four: a spoke would have to repeat
beyond its flank. Two central spokes would require a reciprocal pair.
Properness holds. In the old graph an edit of level at most two cannot
see its new color originally within two steps in the line graph, by the
level-four hypothesis. Different sites' edits are at line distance at
least three. In a newly alternating window each occurrence of a new
color at an edited position therefore requires an edit at its opposite
position at the same site. Edits at that site all split a single old
class. If the other two positions are unedited, undoing the two edits
gives an old alternating window or an old improper pair. If one of them
is also edited, its opposite must be edited at its own site; adjacent
edits cannot be from different sites or from the same old color. This
also explains why two sites can use different replacement colors.

It remains to keep the total cost at most two. The sorted weight vector
is dominated coordinatewise by (0,1,1,2) or (0,0,2,2). Enlarge to such a
vector, and minimize the sum for three distinct nonreciprocal choices.
The finite classification has just one exception up to renaming colors
and sites. Two sites have flank pair {0,1} with weights 0,1,1,2 on
2,3,4,5 respectively. The last has {2,3} with weights 0,0,2,2 on
0,1,4,5. To reproduce the classification, fix the first flank pair and
increasing weights on its complement. For each of its two weight types
use all 270 labeled maximal profiles at the other sites. Check all
4³ choices. Each first type has four failing rows. The checker constructs
the entire orbit of the displayed exception independently and compares
membership row by row. [Classification and tree replay](mixed_vacancies.py)

In the exception use 2 at the first site. If the last site's actual
weight on 4 is at most one, assign 3 at the second and 4 at the last.
If its weight on 5 is at most one, use 4 and 5. Otherwise all four
second-level incidences there are real and used by 4 or 5. Both flanks
are real and distinct with distinct far ends, and neither far end has
an additional edge of color 3. Recolor the old 3-flank to the local
vacancy (0 or 1), and use 3 on the spoke. Use 4 at the second site,
cost at most one. The resulting spoke triple (2,4,3) avoids reciprocity:
at the last site the new flank pair is {2,0} or {2,1}, and the other
sites have flanks in {0,1}. The same window and transfer proof applies.
Padding only creates additional forbidden choices. Parallel flanks
cannot saturate four second-level incidences.

For sharpness use three disjoint rooted trees having the displayed flank
pairs and weighted second levels. At each {0,1} site give its two flanks
child colors (3,5) and (4,5) respectively. At the {2,3} site give both
flanks child colors (4,5). Beyond each child edge append a leaf edge
repeating its flank color. Each old coloring is star, as a four-edge
alternation cannot pass between the two flanks and no branch has a
four-edge alternation. An unchanged first-type branch forces spoke 2.
An unchanged last branch forces 0 or 1. Two unchanged branches of the
first type need the same spoke. One unchanged branch of each type has
reciprocal spoke and flank colors. Thus every solution changes at least
two old edges. The checker excludes all 21,600 zero/one-edit trials
and verifies the construction attaining two.

The checker also connects the three trees by paths and attaches a copy
of K₄ with one subdivided edge to a further leaf. This gives a connected
exterior of **star chromatic index exactly six**. The subdivided K₄ has
no five-coloring (the saved exhaustive check terminates after 6,530
trials), and an explicit star six-coloring is given on the entire
exterior. Each terminal retains a local vacancy. Restriction to the
three original trees still forces two edits, and the constructor
verifies two edits suffice on the connected graph. Thus the hypothesis
can apply even when a five-coloring of the exterior is impossible.

## A sharp criterion without a local vacancy

At each terminal fix the original first palette Aᵢ of at most two colors.
Let Lᵢ be a set of *individually attainable* spoke colors. To attain p,
a repair must keep the original flank colors, preserve the exterior star
coloring constraints, and leave p absent from both old edge levels.
Different p may use different repairs. Suppose each repair changes only
edges through level r, for r≥1, and sites have pairwise distance at
least 2r+3. Then choices from the three lists can be performed independently:
any four-edge old window meeting edits from two sites gives a terminal
path of length at most 2r+2. A repair also cannot reach either of the
first two levels at a different terminal. (The weaker bound six above
used guarded transfers.) For the special case r=1 the bounds still
exclude any effect on the first two levels at another site.

If the three positive list sizes in increasing order dominate **(1,3,4)**
or **(3,3,3)** coordinatewise, G admits six colors. Choose distinct
pᵢ∈Lᵢ avoiding reciprocity and use the previous spoke-window check.
Here are the details of the finite choice assertion for two-element
flank sets; smaller flank sets are addressed below.

Fix p at site 0 and trim the other lists. At site i discard A₀ when
p∈Aᵢ and discard p otherwise. The remaining choices are precisely those
compatible with p. A single choice at one site forbids at most two
at another. For sizes (1,3,4) the trimmed list at 1 is nonempty. If
at least three remain at 2, choose at 1 first. Otherwise exactly two
remain at 2, p∈A₂, and A₀,A₂ are disjoint. Write B for the two colors
outside these flank sets. A surviving choice q at 1 can forbid all of B
only if q∈A₂ and A₁=B. In this case p∉A₁, so at least two choices at
1 survived removal of p, but only one lies in A₂ minus {p}.

For (2,3,3) we characterize failure. If p from the first list is in
A₁ alone, the trimmed list at 2 has size at least two. For failure every
survivor at 1 must then lie in A₂, and all survivors at 2 must lie in
A₁. The latter is impossible since p was removed at 2 and p∈A₁. The
case p∈A₂ alone is symmetric. If p belongs to neither, both trimmed
lists have size at least two. Failure forces these lists to equal A₂
and A₁ respectively: any choice outside the opposite flank pair only
forbids itself. In particular A₁,A₂ are disjoint, and both original
lists included p. Now choose the other first-site color p′. The color
p survives in both trimmed lists and belongs to neither flank pair.
Consequently failure requires *both* trimmed lists to consist only of p,
forcing p′∈A₁∩A₂, impossible. Thus in a failing triple every first-site
choice lies in both flank pairs. This forces L₀=A₁=A₂ and the two other
lists both equal A₀ together with the same extra color. Indeed trimming
A₀ leaves nonempty lists outside A₁=A₂; any distinct choices work.
For (3,3,3) every two-element sublist of L₀ would therefore have to
equal A₁, an impossibility.

It suffices to trim lists to the asserted sizes at the start. Each then
has size at most four, so a smaller flank set can be padded to size two
avoiding its trimmed list. For larger lists where an original flank is
absent, the same trimming argument applies directly. For sharpness, sizes
(2,3,3) and (2,2,4) can fail on actual trees at arbitrarily large repair
radius, with all three terminals in different components and the specified
colors individually attainable. All smaller positive triples outside
the criterion follow by restriction when lists have capacity four.
These obstructions concern a prescribed local repair: the joined trees
themselves admit five colors. [Tree constructions](six-list-trees.md)

## Verification and attribution

Run `python3 mixed_vacancies.py` and `python3 six_list_trees.py` in this
directory. See also the [rare-color extension](rare-color-tree.md) and
[deletion bound](forest-deletions.md). The [problem registry](https://lefttosolve.com/p/opg-star-chromatic-index-of-cubic-graphs)
still listed the general question as open on 3 December 2026.
The [supplied Halin-graph paper](https://doi.org/10.3934/math.2026124) concerns
a restricted family. These results leave the arbitrary dense six-color
exterior unresolved.

Nazeeh Abdul-Hadi specified the multigraph question, source alignment,
certification requirements and publication conditions. OpenAI Codex
developed the arguments, finite classifications and implementations.
A separate Codex reviewer rederived the exceptional cost orbit and
checked the tree transfer and window arguments.

Lean 4.33.1 kernel-checked both list thresholds in [SixLists.lean](SixLists.lean).
Run `lean SixLists.lean`. Its two axiom reports contain propext,
Classical.choice and Quot.sound. The local lists must still be realized
in the actual graph by the written arguments above.
