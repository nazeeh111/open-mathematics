# A forest whose terminals have different kinds of six-color repair

Let H be the exterior of an induced forest in a finite loopless subcubic
multigraph. Prescribe a star six-edge-coloring of H. Suppose each cut
edge has its own exterior terminal and distinct terminals have distance
at least seven in H. At each terminal require **either** of the following:

* Some name is absent through its first four exterior edge levels.
* On its first five exterior edge levels the coloring is strong, meaning
  distinct edges at line distance one or two in that subgraph differ.

Then the forest can be reattached in six colors. At a strong terminal
at most one old edge needs to change. At a vacant terminal one
color-class transfer changes at most two old edges. The missing names
and terminal types can vary arbitrarily.

The [finite tree lemma](strong-forest-states.md) supplies a strong coloring
of the interior with leaf copies of the cut edges. At a strong site, a
first-flank edit is justified by the [one-vertex argument](strong-insertion.md).
When the spoke p is absent on the original flanks and occurs on exactly
one second-level edge, recolor that edge properly. At most five names
occur at its endpoints, including p. Every old window affected is inside
the first five levels. If the edit is at its end the other three edges
cannot alternate, and if internal its two neighbors cannot have equal
color. In both cases this follows from old strongness. The new spoke p
is cleared through level two. An unedited spoke choice is individually
legal because the first three old edges cannot alternate. At a vacant
site the [local transfer lemma](independent-vacancies.md) applies.
Underfull sites may be padded as in the single-site proofs, or their
absent flanks treated as pendant edges discarded after the operation.

Changes at distinct sites, each within two edge levels, cannot meet a
common four-edge exterior window: such a window would give a terminal
path of length at most six. A new window on one side is checked in its
pendant model (two external pendants cannot meet one such window).
In a mixed window containing an internal cut edge, start from that
edge. A repeat of its color two positions away across an ordinary
interior edge is impossible by strongness. A repeat across an exterior
flank yields alternation only when the flank color equals the next
color on the inside; the tree lemma excludes this via its continuation
set D. If the two central edges are cuts at the same interior vertex,
the forbidden pattern is exactly reciprocal flank membership. These
cases also cover squares. Properness at both ends is built into the
choices. This proves the claimed coloring.

The [constructor](mixed_forest_repair.py) checks proposed edits on
the actual named edges, stores compatible states bottom-up, recovers
the color choices, and checks the final graph. Run it with Python 3.10+
and run `python3 strong_forest_states.py` to reproduce the universal
finite closure. The latter computes all 2,826 masks reached, with at
most 12 failures among 60 incoming states and at least 30 states supplied
by a root at an inside leaf.

## Two restrictions on a minimum counterexample

Let G now be simple and let v be cubic. In a minimum-order counterexample
H=G−v admits a star six-coloring. Fix any such coloring.

1. If G has girth at least 2R+12, an outward path from v reaches depth R
   such that **at every nonroot site on this same path**, its first four
   descendant edge levels use all six names and its first five contain
   a bichromatic three-edge path. Indeed, the ball through depth R+5 is
   a tree. Start the inside set at v. Stop each outward branch if it
   has either of the two terminal properties; otherwise include that
   vertex and continue. If there is no such path, all branches stop
   by depth R. The resulting tree has diameter at most 2R−2. Identified
   cut ends or an exterior terminal path of length at most six would
   close a cycle with at most 2R+6 edges. Exterior guards lie in the
   forward subtrees of the explored ball. Reattachment contradicts
   the counterexample. Failure of strongness on the forward tree
   gives the stated three-edge path by properness.
2. If the coloring of H has at most m bichromatic three-edge paths
   in total, then v can be restored at girth **4m+8** for m≥1 (and at
   girth six when m=0). For the first step use the [one-vertex
   lemma](strong-insertion.md): if the first four levels at every
   terminal are strong, insertion already succeeds. Otherwise a terminal
   has a bichromatic three-edge path in its depth-four tree. At least
   one endpoint of this path lies two or more levels below the path's
   closest vertex to the terminal, so that closest vertex is at depth
   at most two. Add a shortest path from v hitting that vertex, of
   length at most three. This removes one original defect.
   In subsequent steps, whenever a cut terminal fails the strongness
   test, its depth-five exterior neighborhood is a tree (girth ≥12).
   A witnessing three-edge path in that tree has a vertex at depth at
   most three by the same argument. Add a shortest path from the inside
   hitting that vertex, of length at most four. Each step removes a new
   original witness. The selected paths therefore have at most
   3+4(m−1)=4m−1 edges. A chord, a repeated cut terminal, or an exterior
   path of length at most six between cut terminals would give a cycle
   of length at most 4m+7. Thus the induced inside is a tree and its cut
   satisfies separation seven. When no witness remains at its terminals,
   use the forest theorem. Only defects encountered at the boundary
   need to be removed.

The bounds concern prescribed colorings. A dense six-coloring with
many alternating paths can still extend. The [general multigraph
question](https://lefttosolve.com/p/opg-star-chromatic-index-of-cubic-graphs)
remained open at the status check. Nazeeh Abdul-Hadi specified the exact
question, certification standard and publication requirements. OpenAI
Codex developed the reductions and performed the finite checks. The
forest closure and these structural consequences are outside Lean.
