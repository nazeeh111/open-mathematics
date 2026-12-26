# Replaying the rank-three reduction

This directory treats a restricted rank, and does not decide the length-333 problem.
The integer computations start with no list of admissible totals or frames.
Run with Python 3.11 or later and a C++17 compiler on a POSIX system.
Run without Python optimization flags. The optional `CXX` variable names the compiler.

```sh
python3 -B run.py /path/to/new/local/cache
```

The command compares two enumerations, checks the finite-field tests,
matches symmetric alphabets with the seven explicit templates and
reconstructs the remaining signed multiplicities. Use the same cache
to resume. Use a new empty directory for independent verification.

* `totals.cpp` writes one representative of each of 43,134 classes.
  `check_totals.cpp` verifies that their union has the independently
  counted cardinality 167,668,704.
* `frames.cpp` and `check_frames.cpp` generate frames in two different
  orders and compute the column products in different bases. Their
  9,551 final records agree as sets. Column codes are six base-seven
  digits in the order zero, 1, ω, ω², −1, −ω, −ω².
* `planes.py` works in the ordinary polynomial basis modulo
  $X^6+X^3+1$. It checks the order-nine cases and the signed Gram
  embeddings into `templates.in`. It passes 84 other spans with
  specified totals to `moments.py`.
* `moments.py` uses the entire alphabet in each span. A table names
  21 cases and gives bases for the later computations. The code checks
  the table against the enumeration, including every unnamed case.
  Naming a case does not by itself exclude any column.

## Terminal calculations

The two order-nine tests use `nine.cpp` and `check_nine.cpp` in the default run.
They independently recover two centers and zero matches on both.

Append any of the following flags to the replay command. `--all`
runs all five groups. Each binary is rebuilt from the supplied source.
The C++ programs use the population count and bit scan builtins of
GCC and Clang. The longer computations write one receipt and one text
result per interval. A fresh verification regenerates the interval data.
The program checks these receipts when resuming. Only reuse a cache you
control. A digest does not certify a computation by itself.

| Flag | Programs | Coverage |
| --- | --- | --- |
| `--symmetric` | `symmetric`, `check_symmetric` | Seven explicit rational Gram templates, with the 37 coordinate reflected. |
| `--reflected` | `reflected`, `check_reflected` | Cases 11, 14 and 15 after the linear involution test. |
| `--rational` | `rational`, `check_rational`, `five`, `check_five` | Cases 80 through 83. |
| `--binary` | `binary`, `check_binary` | The 31 input rows covering cases 17, 21, 28, 31, 73, 75 and 76. |
| `--affine` | `affine`, `check_affine`, `affine.py` | Four independent columns of affine dimension three. |

`residues.py` derives the congruence restrictions from the independent
coordinates of the full lag matrices. It verifies the input rows in
`binary.in` and their coverage using the calculated multiplicities.
It checks cases 18, 19 and 20 directly. Cases 13, 16, 34 and 72 have
no multiplicities compatible with the involution.

`terminal.py` reconciles the different support normalizations. The
binary programs use the same two equations. One solves a quadratic
over the real subfield. The other enumerates the norm-one subgroup
and uses its traces, after centering the distinguished support by its
sum of positions. A mask hit is passed to `signs.py` and
`check_signs.py`. The latter uses local differences and independent
row reduction. They compare solution dimensions for each mask and
require every exact lift to fail. A surviving harmonic word would need
further testing on the original signs.

Both binary calculations give the same 1,493 triples after affine
normalization. Every one fails the linear sign test. This conclusion
applies only in the linear rank-three argument.

## Affine dimension

The four-column enumeration runs in 13 pieces for the first program
and four for the second. Both count 353,193,844 assignments with ordered
ties, 238,295 after the first rank condition and 13,388 independent
frames after the cubic test and the independence check. Their intermediate
tests need not run in the same order.

The first program solves the integral multiplicity equations by row
operations. The Python check deduces the four frame counts by substitution
and independently recovers the eight surviving frames. It checks their
distance tables and the products for the last two frames. The mathematical
exclusions from those identities are in the paper. This proves a necessary
condition in every alignment of the two sign words. It leaves the search
in affine dimensions at least four open.
