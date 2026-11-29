# Lean verification

Run `lean PolygonalizationCounting.lean` from this directory with Lean 4.19.0.
The file imports only Lean's bundled `Std` library.

Vertices are labelled by natural numbers. Fix the starting vertex at label zero
and record the remaining vertices in traversal order. For a duplicate-free tail
of length at least two, `canonical_reverse` proves that exactly one traversal
direction places the smaller neighbor of zero first.

`accepted_length_eq_twice_canonical` verifies the counting normalization.
If mapping reverse across the directed enumeration permutes it, including its
multiplicities, and the Boolean acceptance test is invariant under reversal,
then the directed accepted count is twice the canonical accepted count. In
particular, `complete_orders_accepted_length` proves this identity for any
enumeration that lists each permutation of the supplied non-root labels
exactly once. It derives reversal closure from that completeness condition.
The geometric simplicity test is represented by the abstract reversal-invariant
predicate. The verified result is the orientation normalization.
