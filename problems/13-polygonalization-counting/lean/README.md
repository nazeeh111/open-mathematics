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

## Endpoint embedding counts

Run `lean EndpointEmbeddings.lean` from this directory with the same toolchain.
The file formalizes the recurrence used by the near-line and near-hull
algorithms. Positions are zero-based and slot lists are stored in reverse
order. For a nonempty list of positions of length `m`, use the entry ending
at `m - 1` to pin the last slot. The first slot is pinned to zero.

`mem_embeddings` proves that the explicit list contains precisely the legal
assignments, and `embeddings_nodup` proves that each occurs once.
`length_initial` and `length_step` derive the base row and transition from that
list's length. At a matching position, an adjacent transition uses the single
preceding entry, and a long-run transition sums all earlier entries. This
verification covers the combinatorial multiplicity of a fixed signature.
