# Balanced cuts in Lean

`BalancedCuts.lean` models an arbitrary complex-valued eight-leg tensor with
six symbols per leg. A permutation orders the legs for a four-versus-four
flattening. The rows and columns are indexed by four symbols, giving a
matrix of size 1296 by 1296.

- `rowGram_opposite` proves that an identity row Gram matrix for one ordered
  cut implies the identity row Gram matrix for its complementary cut.
- `normSq_sum` proves that a single identity row Gram equation forces the
  squared norm of the scaled tensor to equal 1296.
- `normalize_normSq_sum` and `normalize_rowGram` prove that dividing the tensor
  by 36 produces a unit vector whose reduced matrix on that cut equals
  the identity divided by 1296. The same applies to the complementary cut.

These conclusions are conditional on a cut equation. Existence of a tensor
satisfying all cuts simultaneously remains open in this formalization.

With Lean 4.19.0 and Lake, run these commands from this directory.

```sh
lake update
lake exe cache get
lake build
```

The file prints the theorem dependencies for an axiom check. Each audited balanced-cut theorem
uses only `propext`, `Classical.choice`, and `Quot.sound`.

## Candidate checks

`CandidateChecks.lean` uses Laplace expansion of integer minors followed by
reduction modulo 2 or 3. Its edge order, weights, and representative cuts
match [candidate.py](../candidate.py), which instead uses modular elimination.
The check yields 28 cuts of rank pair `(4, 4)`, four of `(3, 4)`, and three
of `(2, 2)`, with the seven deficient cut labels fixed by a second theorem.

The largest order of a nonzero minor equals the rank over a field. This
standard bridge and the Fourier and controlled-phase arguments in
[candidate.md](../candidate.md) give the interpretation of the finite
arithmetic check. Lean also verifies that any assignment of unit-modulus
phases to the eight pairs of binary and ternary symbols gives a unit vector
when the amplitudes have scale `1/1296`. The phases of the candidate have
unit modulus because their exponents are purely imaginary.

The finite minor checks use kernel reduction and depend on `propext`. The normalization theorem uses
`propext`, `Classical.choice`, and `Quot.sound`.

## Split-sector purity bound

`SplitPurity.lean` verifies the affine certificate for the 33 active rows
exported from [split_purity.py](../split_purity.py). The rational arithmetic
checks prove nonnegativity of the weights, cancellation of the 49 other
coordinates, a coefficient of `-1` at the target coordinate, and a constant
of `3/16`. The real-valued theorem `sectorBound` takes the 33 row inequalities
as hypotheses and concludes that the coordinate for sector purity is at most
`3/16`. The derivation of those inequalities from a six-level AME tensor is
given separately in the mathematical write-up.

## Bell phase tangent check

`BellTangent.lean` rebuilds the balanced cuts, displacement bases and
character matrices from the binary and ternary Bell phase weights. Among
the 28 cuts where both frequency maps are invertible, a nonzero binary
mode fails on at least 12 cuts and a nonzero ternary mode fails on at
least six. Each minimum is attained. The two exact counts agree with
[the Python frequency audit](../bell_tangent.py).

The theorem `productCutBound` gives the corresponding cardinality result
for intersecting the survival sets. If one factor fails on at least six
of the 28 cuts, the product preserves at most 22. The interpretation of
the modular frequency tests as Fourier-linearized phase equations is
the mathematical bridge. The finite checks use `native_decide` and depend
on `Lean.ofReduceBool` and `propext`. The cardinality theorem uses only
`propext`, `Classical.choice`, and `Quot.sound`.

## Even-total moment obstruction

`ParityMoment.lean` proves that a nonnegative mass supported on totals
0, 2, 4, 6 and 8 cannot have the first four factorial moments
`8p, 56p^2, 336p^3, 1680p^4` at bias `p = 1/3` or `p = 1/6`.
The test polynomial `x(x-2)(x-4)(x-6)` is nonnegative at each
allowed total. Expanding it in falling factorials forces its expectation
to be `−16/27` or `−127/27`, respectively. The theorem takes the moment
equations directly as hypotheses.

## Ternary edge-word obstruction

`TernaryEdges.lean` enumerates all 27 words in `Fin 3 × Fin 3 × Fin 3`.
Its search chooses each next word and keeps only candidates whose
differences from the chosen word contain residues 1 and 2. Lean proves
that any pairwise-compatible list would be found by this search and checks
by kernel reduction that the search fails at length five. Taking a
five-word prefix rules out six words. The reduction from Hadamard edge
tables to the word condition is given in [the edge argument](../ternary-edges.md).

## Binary symmetry count

`SymmetryCount.lean` derives the size bound 48 from the four stated real
inequalities and the size identity. It derives rank at most five when
the size is a power of two. The rank theorem takes these identities and
inequalities as hypotheses. Their derivation from the symmetry assumptions
is in [the mathematical argument](../binary-symmetries.md).

The same file constructs the binary labels at all eight sites and checks
by kernel reduction that the 32 words are distinct, closed under binary
addition, and pairwise orthogonal for the symplectic form. The weight
counts at 0, 6 and 8 are 1, 28 and 3.

## Odd-dimensional spectral gap

`OddSpectrum.lean` proves that in odd dimension, real sine and cosine
coordinates on the unit circle with zero sine sum have squared cosine
sum at least one. The proof uses the parity of the integer sine-sign sum.
When the cosines also sum to zero, expanding the squared spectral values
proves the two-weight purity lower bound. The file also proves the
pointwise eigenvalue upper bound for a nonnegative cosine coefficient.
The spectral formula for two orthogonal maximally entangled vectors is
derived in [the mathematical argument](../five-channels.md).

## Seven-site postselection

Run `lake env lean SeedSyndrome.lean`. Lean 4.19.0 checks the Steane weight-four masks and the syndrome probability inequalities for the Steane and exceptional hyperplanes. The proofs take the normalized distribution and its vanishing character moments as hypotheses. The quantum derivation of these hypotheses and the graph catalogue enumeration are given in the [syndrome proof](../seed_syndrome.md). The printed axioms are standard Lean axioms.

## Exact coefficient normalization

From the problem directory run `lean lean/TritCandidate.lean` using Lean 4.19.0. The elaborator reads the checked-in coefficient table as integer numerals. Kernel reduction proves that it has 256 rows of 18 integers and that the sum of the 2,304 Eisenstein squared norms is exactly 9,001,455. The theorem reports no axioms. The orthonormal graph-character argument and the balanced-cut purity and rank proofs are in the [physical certificate](../trit-candidate.md).

`lake env lean SplitAverage.lean` checks the exact rational evaluation of the Haar-averaged bit-sector purity. The two-copy twirling derivation is in [sector-purity.md](../sector-purity.md#average-over-local-identifications).

## Propagation of common support

Lean 4.19 checks `lean MarginalCompatibility.lean`. Its propagation theorem proves that a common fixed vector for the four starting projectors is fixed by all 35 anchored five-site projectors under the specified product identities. Kernel reduction verifies the finite exchanges. The trace-one reconstruction and the cubic test are in the [projector criterion](../marginal-compatibility.md).

## Six-quhex code

Lean 4.19 checks `lean SixWords.lean` from this directory. Kernel computation proves the pair-error syndrome criterion for the explicit 27 words on all 15 pairs, with no axioms for the finite certificate. The graph-state and error-detection implications are in [six-words.md](../six-words.md). With Mathlib, `lake env lean SixSector.lean` proves the purity inequality and equality conditions from the nonnegative support-energy identity in [six_sector.md](../six_sector.md).

## Separability of overlapping six-site marginals

Lean 4.19 checks `lean SeparableEdges.lean`. From the 25 sector rows for omitted pairs 01, 02 and 34, kernel reduction checks that every weight is positive, all free-purity coefficients vanish, and substitution of the scaled fixed purities gives −3888, or −243 after division by 16. The axiom report lists only propositional extensionality. The quantum derivation of the inequalities and fixed purities, the other forbidden graphs, and unrestricted existence are outside this theorem.

Lean 4.19 checks `lean FiveTritSeed.lean`. Its kernel verifies the ternary support histogram and the two minimum-rank masks for the explicit mixed seed. The stabilizer interpretation and binary coupling problem are described in [the construction](../five-trit-seed.md).
