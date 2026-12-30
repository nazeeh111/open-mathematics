# Sign lifts when a power has degree twelve

The question is whether two sign sequences of length 333 and sum one have combined periodic autocorrelation −2 at every nonzero lag. **It remains open.** This calculation studies the case where the first word is skew and a primitive order-111 squared Fourier magnitude has degree twelve. A skew word has value one at the origin and takes opposite signs at each other pair of opposite sites.

The file `pairs.txt` contains two pairs of *projected* words, with one sequence per line. Digit `d` means the triple sum `2d−3`. They are the two projections previously found for a literal symmetry in [the skew calculation](../../skew/). The new enumeration starts with symmetry of a single squared Fourier magnitude. It allows the entries in a column to change together. The tests of the 333 signs do not impose a multiplier on the signs.

## Reproduce the checks

Use Python 3.11 or later with assertions enabled and a C++17 compiler such as Clang or GCC. The Python dependencies are in the standard library. Set `CXX` to select a compiler. From the directory containing this guide run the following commands in order.

```sh
python3 -B replay.py --cache ../cache --workers 2 --output ../mixed.json
python3 -B exceptional.py
python3 -B projections.py ../mixed.json --cache ../cache --workers 2 --method both
python3 -B degrees.py
python3 -B lift.py --cache ../cache --workers 2
python3 -B few.py --cache ../cache --workers 2
python3 -B changes.py --cache ../cache --workers 2
python3 -B reverse_check.py --cache ../cache --workers 2 --compare
python3 -B boundary.py
python3 -B distance.py
python3 -B direct.py --cache ../cache --workers 2
```

The cache is optional. Start with a new directory for an independent calculation. Reuse only checkpoints you created. A hash detects an incomplete or stale record, and a completed block can be reused after interruption. Use one command at a time. Increasing the worker count affects run time only. The two enumerators in `projections.py` can also be run separately with `--method sums` or `--method rotations`. To save every sign pair from the final checks alongside its 333 integer correlations, append `--output ../lags.txt` to the last command, using a new file name.

## What each calculation tests

* `replay.py` compares the enumeration in `census.cpp` with all 30,135 input records. It verifies the prime proofs and arithmetic obstructions. The inputs that require additional local arguments must also pass the separate verification by `exceptional.py`.
* `degrees.py` rechecks every projected lag and the degrees of the four powers by direct reduction in a basis of the cyclotomic field.
* `exceptional.py` verifies the four exceptional inputs in degree 24 and the three whose ideals could move in degree 72. The checks use integer matrices and exact bounds. There is no dependence on a lattice reduction package.
* `projections.py` completes the 308 pairs of column differences. The first solver uses direct changes of the lag equations and enumerates without any symmetry reduction. The second uses analytic coefficients and a common cyclic rotation of selected triples. They return the same two arrays, with both sums and all 111 lags checked.
* `lift.py` tests the case in which, on each three-cycle of mixed triples, the exceptional sign has either a common depth or three distinct depths. It also computes the possible support sizes by a weight enumerator over the field of three elements.
* `few.py` checks all five small nonzero support cases, trying both overall signs. Its input tables come from the lag sums of actual sign words. Each surviving assignment is checked again on those words.
* `changes.py` enumerates the remaining near symmetries of the signs. The second program `reverse_check.py` constructs polynomials from actual signed correlations in the opposite cyclic order. With `--compare` it checks the two results at every possible distance and combines opposite actions before comparing their totals. `distance.py` handles the other shifts, units, and exchanges using the projections and a separate test on the second word.
* The [two boundary records](boundary.json) contain four sign words of length 333 and both tables of integer lag sums. The program `boundary.py` reconstructs them from the five numbers in the trial records and checks every entry. They differ from the tested images at 82 sites. Their first nonzero lag sums are −18 and 34. Both are rejected.
* `direct.py` compares a shift and bit count in Python with signed products in `lags.cpp`. Each computes every lag of every terminal pair from the constant-depth and five small-support tests. None passes the integer equations.

## Numerical checks

The mixed pair file has SHA-256 `7e9105f76d8cedd947418f23e349d8035f63d81268fa720b6d0b429ef6eeb6ee`. Its entries 127 and 130, numbered from zero, lead to the second and first pair, respectively. The number of distinct first words in this intermediate list is 300.

| Test | First pair | Second pair |
|---|---:|---:|
| Movement patterns including the zero pattern | 29 | 89 |
| Offset trials with nonzero movement | 1,377 | 13,932 |
| Constant-depth pairs satisfying all equations modulo 12 | 31 | 84 |
| Signed orbit sums up to overall negation, of weighted size at most 20 | 1,446,887 | 3,703,192 |
| Direction and action choices reaching the linear test for near symmetry | 1,151,644 | 4,816,921 |

The five cubic tests have 320, 2,986, 2,967, 341 and 327 candidates before the last lag conditions. The 115 constant-depth pairs and these 6,941 assignments are test cases for the integer check. They are not proposed solutions.

## Data format

Each xz file contains one JSON array per line.

* `inputs.txt.xz` gives the first row parameter and six tile labels followed by a factorization, a single parity witness or a null entry for a negative norm.
* `primes.txt.xz` lists 50,242 primes beyond the trial division range. Each row contains the prime, a base, and the complete factor list for the prime minus one.
* `bases.txt.xz` indexes the 10,430 inputs left by the initial tests. Each relative norm class supplies one integer vector, a 24-dimensional basis, or a reference by a null entry to the exceptional test.
* `exceptional.txt.xz` records the local congruences and bases for those cases and for the remaining noninvariant choices. The tests reconstruct the admissible local possibilities, verify every index and check all necessary trace conditions.

Both implementations agreed on all 2,349,648 lag values, including lag zero. The digest printed by `direct.py` for the signs and values is `26632d1ae3b4afc0074f2f3c071fa613d767b5e4068b3dc865a8b6ea1637f163`.

The verification distinguishes the exhaustive calculation on the two projections from the restricted tests on sign placements. The latter leave other irregular placements open.
