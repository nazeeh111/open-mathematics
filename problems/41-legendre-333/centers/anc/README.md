# Autocorrelations of the individual 37-point rows

Write a 333-point word at coordinates modulo 9 and 37. This directory
tests a condition on each row of the resulting array. It does not
assume a common multiplier of the two words.

* At length 37, a sign row has multiplier 10 up to translation if
  its autocorrelation is invariant under 10. The same implication
  holds if that invariance is only required modulo 5.
* In a putative normalized length-333 Legendre pair at least two
  of the eighteen rows fail invariance of their autocorrelation
  under 6 modulo 8.
* If every row has the first symmetry and each word uses at most
  two distinct centers, then both words have multiplier 10, with
  independent translations. The common-multiplier case itself
  remains open.

## Verification

Run `python3 -B audit_rows.py` here with Python 3.10 or later.
This regenerates all 446,355 classes with the first autocorrelation
symmetry modulo 8, checks an order-four counterexample, and recomputes
the cubic row sets and the short profiles. It checks sums, individual
examples and equivalences in the recorded results. To establish the
completeness of the remaining enumerations use

```sh
python3 -B audit_rows.py --full
```

This also runs the second field calculation, all 1,857,283,155
nonconstant binary necklaces up to sign, and both enumerations of
the 402,977 classes of length-nine projections with their center
tests. It requires a C++17 compiler with the GCC or Clang bit-count
and trailing-zero intrinsics. Assertions must be enabled.

Set `ROW_CACHE` to a private empty directory to retain completed
tasks across invocations. Use the same directory to resume a run.
The default is a temporary directory removed on exit. Each cached
result records a digest of its inputs and output. Delete or rename
the cache to force a fresh run. Only checks on fresh enumeration
verify the rejection of candidates omitted from the saved results.

## Record format

`rows.json` records three plain-text outputs. In `necklaces`, each
count gives minority weight, order, number of necklaces, number
admitting the multiplier and the histogram of the gcd of
the correlation differences divided by four, beginning at zero.
A bit in an example is a minority position. In `paired` the
totals give the smaller order-three spectral power, the count
up to independent dihedral actions, the count after simultaneous
decimation and the number of nonconstant center assignments.
The second calculation in `partitions` uses a different normalization.
The two exceptional assignments are checked after canonicalization
of the sums and centers together. Both use a sum divisible by three,
which is impossible when all rows admit multiplier 10.
