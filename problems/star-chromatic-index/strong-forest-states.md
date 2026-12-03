# Boundary states for a forest with two kinds of terminal

This is the finite choice lemma for reattaching an induced subcubic forest.
It allows two terminal descriptions in the same tree. Colors are 0 through
5. At a terminal record the spoke color p, the resulting first flank
palette A, and a set D of colors in A: each color in D can continue from
the terminal across its flank to an edge of color p. Supersets of the
actual flanks and continuations are safe. Alongside an ordinary forest
edge of color c at the inside end require c outside D. For two cut
edges coming from that end require distinct spoke colors, no reciprocal
membership in the two flank palettes, and each color outside the other's
D. Subject to these tests, **every finite subcubic tree has a strong
six-coloring of its edges and cut pendants** when its terminals have
arbitrary profiles from the following two families.

* For a locally strong terminal use the 540 padded profiles of
  [the one-vertex insertion lemma](strong-insertion.md). Keep its
  original choices and its first-flank swaps. Augment the original
  choices with the following edit. When proposed color p occurs beyond
  at most one flank, clear it from both second levels. There is at most
  one actual p-edge to recolor; its endpoints together forbid at most
  four other colors, so a proper replacement exists. The resulting
  choice has the original flank palette and empty D. For two possible
  occurrences keep the original choice with its stop set. Local
  strongness through level five protects old-only four-edge windows
  meeting a second-level edit. Clearance protects its new pendant.
* For a locally vacant terminal choose a blank b and a two-set A
  avoiding b. For every p, the transfer p to b on the first two levels
  gives empty D and replaces p in A with b if p belonged to A.
  This gives 60 padded profiles. Its validity uses the [independent
  vacancy lemma](independent-vacancies.md).

In both descriptions a selected choice at one site entails at most one
operation. A vacancy transfer may change two old edges of one color.
Missing tree children can be supplied as dummy cut pendants with arbitrary
profiles and then discarded. This padding is only in the finite state
calculation.

## Binary recurrence

Use a rooted tree with one incoming edge of color c, and let Q be the
three colors incident at its preceding parent. Thus c belongs to Q.
There are 60 states (Q,c). Each subtree gives a mask of **failed**
incoming states. For a state at the top vertex, choose the ordered
colors a,b of its two child edges distinctly outside Q. There are six
ordered possibilities. The current vertex's palette is P={c,a,b}.
For an interior child on a the test is that its mask does not contain
(P,a), with the corresponding test (P,b) on the other side. A terminal
child on a must instead have a choice with spoke a whose D avoids both
c and b. If both children are terminals, also test their reciprocal
flanks. These conditions exactly express the declared local tests.
They enforce strongness on the tree with its cut pendants: the child
edges avoid the entire preceding palette. Different subtrees have no
further common variables. The incoming state fails precisely when none
of its six ordered possibilities passes.

The [checker](strong_forest_states.py) first constructs all failed-state
masks for two terminal children. For the fixed incoming state
Q={0,1,2}, c=0, exactly 315 of the 600² ordered terminal pairs fail.
Any other incoming state is a common permutation of this representative.
Permuting both profiles along with the state recovers exactly the table
for that state. The two types are distinguished by the lengths of their
stored far sets; the vacancy type has two identical singleton sets
encoding b. Its two flanks are treated symmetrically.

Start the family with the distinct masks just obtained. At each iteration
adjoin every mask obtained with (i) two interior children, or (ii) one
interior and one terminal child. Interchanging children preserves the
result since the six ordered assignments are closed under reversal.
All color names permute together. Hence it suffices to use one left
interior mask per orbit, all right masks or terminal profiles in the
original labels, and close each output under all 720 permutations. For
each state the two children reject some subsets of the six assignments;
their union must contain all six for that state to be marked. There
is no deletion of dominated masks. The exact successive family sizes
are 336, 2,466, 2,826, 2,826; the corresponding orbit counts are 5, 19,
20, 20. Equality of sets is tested at termination. By induction on
height this covers all finite rooted subtrees. No member of the
fixed family forbids more than 12 of the 60 states.

For a nontrivial tree, root at an interior tree leaf, with one interior
edge (color c) and two cut children after padding. Enumerate assignments
to the two cut children, now with colors in Q minus {c}. They must be
compatible with one another and their D sets must both avoid c. For each
ordered pair of decorations this supplies at least 30 states (Q,c) to the
sole interior child. At most 12 can be forbidden. For an isolated vertex,
the checker tests three terminal choices pairwise and finds a compatible
triple in every row. Both root tests normalize just the first terminal
profile: its two far pairs have intersection size 0, 1 or 2, or it
belongs to the single vacancy-profile orbit.

Run `python3 strong_forest_states.py` with Python 3.10 or newer. The
finite closure certifies the local choices and counts. It is a Python
computation; realization of the edits in the graph uses the separation
and window arguments of the forest reduction.
