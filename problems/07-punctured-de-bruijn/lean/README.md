# Lean formalization

`Golomb.SpanN` states the unrestricted span-`n` conjecture. The theorem
`Golomb.spanN_up_to_three` covers orders 1 through 3 by exhaustive kernel
evaluation. For arbitrary positive order `n`, `Golomb.ideal_iff_distance`
proves that ideal autocorrelation is equivalent to Hamming distance
`2^(n-1)` from every nonzero cyclic shift.

A cycle of length `L = 2^n - 1` has one code in `Fin (2^L)`, with bit
`i` at position `i` and indices read modulo `L`. The window code puts its
first bit in the lowest position. The punctured premise counts each nonzero
code once and counts the zero code zero times. The autocorrelation uses
signed products with `0 ↦ +1` and `1 ↦ -1` and requires sum `-1` at
shifts 1 through `L - 1`. The recurrence is homogeneous, with one binary
coefficient per position in the window. Having every nonzero state on the
cycle gives the maximal nonzero-state period.

`Golomb.skew_run_obstruction` isolates the combinatorial step of the
Paley family argument. A periodic sequence that complements under
reflection away from zero and has different bits at positions 1 and 3
cannot contain an all-one run of width 4 through the period while avoiding
all-zero runs of the same width. The hypotheses are stated on the integer
lift of the cycle.

Run from this directory with Lean 4.19.0.

```sh
build_dir=$(mktemp -d)
lean -o "$build_dir/PuncturedDeBruijn.olean" PuncturedDeBruijn.lean
lean -o "$build_dir/SkewRun.olean" SkewRun.lean
LEAN_PATH="$build_dir" lean Acceptance.lean
python3 audit.py
```

The independent Python implementation uses tuples, signed multiplication,
and parity of integer dot products. Its exhaustive census also checks
order 4 computationally. Counts are for indexed words, so rotations
count separately.

| Order | Punctured | Also ideal | No recurrence |
| --- | ---: | ---: | ---: |
| 1 | 1 | 1 | 0 |
| 2 | 3 | 3 | 0 |
| 3 | 14 | 14 | 0 |
| 4 | 240 | 30 | 0 |
