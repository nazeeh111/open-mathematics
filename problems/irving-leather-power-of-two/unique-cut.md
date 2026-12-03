# Excluding profiles with at most one full cut

**A normalized order-eight profile with at most one four-swap antichain has at most 252 stable matchings.** With no such antichain the [width-three proof](sparse-width3.md) gives this ceiling. Otherwise cut at the unique antichain C. In either time direction the portion consisting of C and the events before it has exactly one four-antichain. The outward history strictly on that side has width at most three; this remains true in every residual interval of that history.

Consequently both sides of C satisfy the earliest-head inequalities in the [balanced-cut proof](balanced-four.md). On each side the whole-market and residual eight-man bounds may use the width-three table. At each split of the total cost use the two head scores, their opposite-cell restrictions and the ordinary complementary-pair term of the four-cut identity. Both head estimates apply to this same cut. Maximizing over costs and tables is an upper bound even when two tables in the maximum cannot coexist.

Compile `balanced-four-data.local` as in the balanced-cut proof, then run `python3 unique-cut.py | diff - unique-cut.txt`. The [output](unique-cut.txt) takes the maximum with the no-cut width-three bound. In particular every profile reaching the XOR construction's 268 has at least two different full cuts after normalization. This criterion concerns rotation events; the two cuts may share swaps.

An independent replay gave a maximum upper estimate of **242** among the unique width-four joins. The combined ceiling of 252 comes from the separately replayed zero-cut bound.
