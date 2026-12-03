# Prescribed pendant colors in locally strong six-color exteriors

A different repair permits an arbitrary already colored inside, including
cycles. Replace its cut edges by pendant copies and fix a star six-coloring
there. Let every exterior cut endpoint be distinct, with pairwise distance
at least 19 in the exterior. Suppose its prescribed star six-coloring is
strong through the first eleven exterior edge levels at each terminal.
Then the inside colors can be kept and the exterior adjusted to give a
star six-coloring of the joined graph.

Write S for the exterior edges at one terminal, and Nⱼ(S) for their closed
line-graph radius-j neighborhood. Let p be the desired cut color and F the
other colors at its inside end. Move the exterior flank palette A outside
F union {p}. At most two disjoint transpositions suffice: pair each bad
member of A with a distinct name outside both A and the forbidden set.
There are enough since |A|≤2 and the forbidden set has size at most three.

To transpose a,b uniformly on Nₖ, switch all a,b components meeting that
region. Under strongness through Nₖ₊₄ each touched component has at most
two edges and lies in Nₖ₊₁: extending two steps from a seed edge would
repeat an old color at line distance two. Properness is preserved by
switching whole components. Every touched window lies in Nₖ₊₄. If the
new alternating colors were a and b, its old word used only these same
two names, impossible. With one other color, its opposite occurrences
were unchanged, again contradicting old strongness. Untouched windows
remain valid.

For two transpositions take k=6 then k=2; for one take k=2. After the
first, the entire second guard N₆ agrees with a uniform renaming of the
old strong coloring. Finally N₂ is uniformly renamed, enough to keep
the first three old edges of every pendant path from alternating. Flanks
at the two ends of each cut edge are disjoint and p is proper at both
ends. The [cut-gluing theorem](StarCutGluing.lean) applies. Different
terminals' radius-seven supports miss all other radius-ten guards by the
assumed spacing. If every site needs only one transposition, strongness
through seven levels and spacing eleven suffice by the same calculation.

Run `python3 strong_prescriptions.py` to reconstruct the recolorings
for all 60 prescribed color/forbidden-pair choices at two terminals.
Lean 4.33.1 kernel-checked the [exchange safety lemma](StrongExchange.lean)
with only propext, Classical.choice and Quot.sound. Component selection,
distance estimates and the two-stage construction are written arguments.
A separate Codex review checked the support and guard calculations.
