# The 25-cut arithmetic

In a finite poset of width at most two, every antichain is empty, a singleton, or an incomparable pair. If each of the n elements is incomparable with at most two others, counting pair incidences gives twice the number of such pairs at most 2n. The antichain count is therefore at most 1+2n. For n ≤ 12 this gives 25. Every order ideal is recovered by taking the downward closure of its maximal elements, so the same bound holds for ideals.

The Lean model takes an arbitrary finite partial order. Width and the number of incomparable neighbors are explicit predicates on that order. In the order-eight application these predicates concern the Birkhoff coordinates. Their derivation from rotations and attainment of 25 full cuts are external to this counting argument.

Run `lake env lean CutCount.lean` in this directory with its pinned dependencies.
