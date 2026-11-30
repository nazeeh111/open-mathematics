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

## Reflection parity

Run `lean ReflectionParity.lean` from this directory with Lean 4.19.0.
`length_mod_two_eq_fixed` proves that a duplicate-free enumeration closed
under an involution has the same length modulo two as its fixed sublist.
The proof recursively removes a fixed object or a pair of distinct partners.
`selected_reversing_lifts` represents the two directions by a Boolean and
proves that an action that reverses both directions on each fixed object
yields exactly one lift after selecting a preferred direction. This
formalizes the counting step in [the reflection method](../symmetry.md).
The geometric identification of fixed cycles with one-sided paths is proved
in the linked note.

## Regular lifting obstruction

Run `lean RegularSupport.lean` from this directory with Lean 4.19.0.
`no_simultaneous_exposure` proves that no integer heights on the six
specified points admit lower supporting affine planes with integer
coefficients that strictly expose all three edges
`a0–b1`, `a1–b2`, and `a2–b0`. The proof uses equal weighted base
points on the two diagonals of each trapezoid to derive three incompatible
strict height inequalities. The rational case follows by multiplying the
six heights and all three planes by a single positive common denominator.
