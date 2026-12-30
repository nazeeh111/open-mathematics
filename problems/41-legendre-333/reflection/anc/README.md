# Checking the reflection obstruction

This calculation excludes equality of two squared Fourier magnitudes at order 111 when one projected word is skew. The projections have letters −3, −1, 1, 3. The programs impose no multiplier on the second word. The unrestricted length-333 problem remains open.

## Reproduce the calculation

Use the **extracted source archive**. Its `anc` directory contains three compressed data files alongside these sources. They are stored only once in the repository, inside [the bundle](../arxiv.tar.gz). Run from the folder containing the bundle.

```sh
mkdir replay
tar -xzf arxiv.tar.gz -C replay
cd replay/anc
python3 -B check.py --cache ../checkpoints --workers 2
python3 -B second.py --cache ../checkpoints --workers 2
```

The first command using Python suffices to verify the finite claims. The second compares the two solvers on each of the 12,227 final inputs. Use Python 3.10 or newer with assertions enabled and a C++17 compiler supporting the GCC or Clang bit-counting intrinsics. Set `CXX` to the compiler path if it is not `c++`. The Python programs use only the standard library. Compile the article with three runs of `pdflatex paper.tex` from the directory containing the extracted source.

The optional cache lets an interrupted calculation resume after checked blocks. Use an empty cache for a new independent run, or omit `--cache`. Reuse only your own checkpoints. The file hashes detect stale or damaged entries and do not replace the mathematics. Both commands may use the same cache in succession. Run one at a time.

## Where to check a count

| Command in the extracted anc directory | What it checks |
|---|---|
| `python3 -B check.py --only columns` | Both row profiles, the length-37 reduction, its norm and the local character checks |
| `python3 -B check.py --only rows` | Two halves of nine digits each give 148,413,996 labelled choices, 8,245,559 rotations up to equivalence and 126,360 survivors. The list must agree entry for entry with the sorted input records. |
| `python3 -B check.py --only arithmetic` | 409,984 prime proofs above the sieve, the determinant for every input, the constraints on ideals and the Eisenstein norm |
| `python3 -B check.py` | All the above, followed by all binary systems and the integer products in the last table |
| `python3 -B second.py` | A comparison with the cyclic representation, a different field generator, column elimination and an independent final multiplication |

The complete partition in input order by reason for elimination is 43 negative norms, 68,218 parity failures, 19,878 forced nonzero differences, 14,307 size failures, 11,687 failures of the relative norm and 12,227 final trials. The last six counts in order are

```text
100822457  23626208  6213730  15519360  667991  0
```

For the per-input comparison, sort the integer rows by input number and print the number followed by those six counts with one space between integers and one newline after each row. The expected SHA-256 is `61abdded2f49690e5b33579502d4b16b91d69c6d3f1466b7050d72531de08e84`.

## Certificate format

* `lucas.txt.xz` records a base and the indices of the factors of the next prime minus one, with multiplicity. Start at index zero with the increasing list of primes up to 100,000. The program proves each new prime before extending the list.
* `factors.txt.xz` has one record per row, starting at zero. The first two fields give the central letter and the 18 digits for the half-row, with digit 0, 1 or 2 representing −2, 0 or 2. A minus sign requests a check of a negative norm. A leading exclamation point identifies a parity witness by prime index. Otherwise the remaining fields are the prime indices of the complete factorization.
* `units.txt.xz` gives extra witnesses keyed by the same row number. A parity witness here names a prime directly, which must occur in the certified factors. Linear and cubic entries supply numerators and denominators or the corresponding monic cubics. The checker reconstructs all valuations and tests all required combinations. It uses no assumption that a failed search for a generator proves impossibility.

The finite computations are separate from the Lean proofs in the parent project.
