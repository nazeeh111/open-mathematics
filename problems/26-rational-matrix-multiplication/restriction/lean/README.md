# Square multiplication embeddings

Given rectangular maps satisfying `F(B) * G(C) = D(B * C)`, the matrix-unit
coefficient identity groups the output coefficients into one block for each
inner input index. An invertible minor of size `m` in the realignment forces
the intermediate width to be at least `m * n` in size `n`. For size four and
width at most seven, every two-by-two minor vanishes. A nonzero entry then
gives an explicit outer-product factorization of the realignment.

Run `lake update`, `lake exe cache get`, and `lake build` with the pinned
Lean 4.19.0 toolchain and Mathlib revision.
