# Separating the two sign words

The bound in the paper is conditional on symmetry. Suppose that at
least one word of a length-333 Legendre pair has a multiplier other
than 1. Then, even after a relative rotation or reversal, the two
words must differ at least 12 times and agree at least 11 times.
The case of two trivial multiplier groups remains open.

## Small checks

Use Python 3.10 or newer without optimization, and GCC or Clang
in C++17 mode. The split computation uses `__builtin_ctzll` and
`__builtin_popcountll`.
Run these commands from this directory.

```sh
python3 -B projected.py --audit
python3 -B projected.py
python3 -B mixed.py
```

The audit checks counting identities and compares the surviving
centred patterns of the two methods. The default run repeats
the field tests through mass 5, then checks the short lists for
all masses. The mass is the sum of the absolute entries of the
half-sum or half-difference of the two length-37 projections.
The second stage is valid because all surviving order-three patterns
are themselves fixed by the order-three action.

The mixed test covers every half-sum of mass at most nine above a
single unit at the origin. It checks the three possible central
columns when all other columns are zero. With nonzero entries
elsewhere, the 4, 14 and 849 classes of masses five, seven and nine
are tested for possible multipliers at length 111. Four small cases
fail a divisibility test. Finally, the driver calls `even.py`, which
independently generates the 87 even cases and checks every entry in
`even.json`. This step uses Python integer arithmetic. The evidence
includes small proofs of primality, factors of a cyclotomic
polynomial and integer vectors of length 111. Verification uses
trace sums and a binary linear system. It needs no number-field
software. The smaller masses are checked here under the
hypotheses of the paper.

## Full replay

```sh
export SEPARATION_CACHE="$PWD/../replay"
python3 -B projected.py --full --workers 4
python3 -B mixed.py
```

A clean run with an empty cache recomputes all ranges in both
algorithms, together with the tests of the length-nine projections.
Set `CXX` if needed. If interrupted, repeat the command with the
same cache. Results are stored under digests of the inputs and
source, with a checksum on each completed output. Use
`python3 -B projected.py --jobs 0 1` for selected zero-based ranges
or `--reflection` for just the two length-nine computations.
The cached values help with restarting and comparing a run.
Reading the totals alone does not prove a search complete.

* `split.cpp` reduces by affine permutations, restores every
  possible center, and tests three prime fields. An interval
  counts classes and reconstructs the number of labelled inputs
  by stabilizer sizes. `quadratic.cpp` keeps the center at zero
  and reduces only by dilations with a different ordering of
  the two multisets. Its tests are in three quadratic extensions.
  Both algorithms start from the signed masses. Neither reads
  the other program's lists.
* In `ranges.json` each row gives the method, mass, first index
  and excluded end of the interval, then the original output.
  The final output line repeats the mass and interval and gives
  the catalogue sizes (one for the second method), number tested,
  labelled count and six filter counts. The split method counts
  the three reflection tests before the three order-three tests.
  The quadratic method interleaves the counts by field. The
  retained lists are compared after reduction by dilations and,
  for equal masses, interchange. Only these final sets and the
  labelled counts are required to agree.
* `last.cpp` tries residue patterns modulo three, restores every
  compatible integer entry and checks the 37 exact correlations
  at a match. `reflection.cpp` starts with a symmetric row at
  length nine and generates the other from the short half-word.
  `check_reflection.cpp` instead groups the partner entries by
  their three class totals.

The mixed and even checks are independent of compiler and cache.
For a proposed pair of actual sign words, the separate
[integer checker](https://github.com/nazeeh111/open-mathematics/blob/f43187edf9a9a421ef551be2dcbda538a74ba686/problems/41-legendre-333/code/check_pair.py)
checks every requested lag.
