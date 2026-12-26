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

The symmetry and sign tests beyond these reductions are separate computations.
