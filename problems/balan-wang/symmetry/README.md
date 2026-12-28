# Checking the symmetry limit and using the seven arrays

Each row is one sensor. It reports the absolute value of its inner product with a real signal. A larger score means that even the hardest pair of signals is easier to distinguish, after allowing for an overall change of sign.

A **projective symmetry** permutes the sensor lines by one invertible linear map. The lengths of individual rows can change. For example, rotations and reflections preserve the lines of a regular polygon. We compare against every full-spark array with more such symmetries than sensors and longest row at most one. Full spark means every square block of rows is invertible.

The [paper](../symmetry.pdf) proves a stretched exponential upper bound for this class and a weaker one for all transitive symmetry groups. A transitive group can move any sensor line to any other. The universal exponential conjecture for arbitrary sensors remains open.

## Use a design

Run these commands from the problem directory or from `anc` in the source archive. The [array files](arrays/) give integer **directions**. Divide each row by its own Euclidean length. The certificates concern this exact operation. The following NumPy example approximates it in double precision.

~~~python
import json
from pathlib import Path
import numpy as np

record = json.loads(Path("symmetry/arrays/m11.json").read_text())
a = np.array(record["rows"], dtype=float)
a /= np.linalg.norm(a, axis=1, keepdims=True)
x = np.ones(record["m"]) / np.sqrt(record["m"])
readings = np.abs(a @ x)
print(a.shape, readings)
print("Certified lower bound for the exact array", record["lo"], "/", record["den"])
~~~

The score is the smallest singular value encountered when taking as many rows as the signal dimension. The middle two columns below use units of one millionth. The bounds are rounded outwards. The last column is a separate comparison for nearly optimal symmetric designs.

| Dimension | Sensors | New score at least | Symmetric score at most | Error coefficient ratio at least |
|---:|---:|---:|---:|---:|
| 11 | 21 | 172.689 | 108.164 | 2.009 |
| 12 | 23 | 108.845 | 36.196 | 2.306 |
| 13 | 25 | 35.167 | 12.037 | 2.593 |
| 14 | 27 | 22.675 | 3.982 | 2.861 |
| 16 | 31 | 4.612 | 4.450 | — |
| 17 | 33 | 4.473 | 4.450 | — |
| 18 | 35 | 4.473 | 4.450 | — |

The error ratio divides the competitor's coefficient by the new array's. We require the competitor to reach at least 99.9% of the best symmetric score. For independent Gaussian noise of standard deviation $\sigma/\sqrt m$ per amplitude, clip negative readings at zero and minimize the amplitude least-squares error globally. For signals with no zero reading almost surely, the expected squared reconstruction error up to sign divided by $\sigma^2$ tends to

$$
 J(A) = \operatorname{tr}((A^\top A)^{-1})/m .
$$

For each pair of arrays in the comparison, the factor of two also holds for expected squared error over the noise at every $0<\sigma\le 10^{-11}$ on a set covering at least 98% of the unit sphere. That set may depend on the pair. This is a tiny sufficient noise range. The result does not predict performance of a local solver or a physical instrument.

## Verify the bounds

These programs use Python 3.11 or later. The mathematical checks need only its standard library. They work under `-O`.

~~~sh
python3 -B -O symmetry/proof.py
python3 -B -O symmetry/second.py
python3 -B -O symmetry/arrays.py
python3 -B -O symmetry/risk.py
python3 -B -O -m unittest discover -s symmetry
~~~

- `proof.py` lists the eligible sets of Fourier frequencies up to multiplication by units. It bounds all competing choices of nonnegative weights using sparse integer vectors. Each [order file](orders/) gives the dimension and pairs of a frequency list and its probes. A probe gives a positive integer mass and an integer vector supported on at most $m$ rows. Strict comparison is required.
- `second.py` enumerates spectra before quotienting. It checks coverage and recomputes the upper bounds from scratch. The roots of a polynomial built from Chebyshev polynomials enclose the cosines. Floating point only suggests intervals. Integer signs, ordering and the root count certify them.
- `arrays.py` checks all seven integer arrays. For the two-circle construction, `ell_bound.py` keeps the largest product for each number and group sum of selected rows. This bounds every row exchange, including blocks never sampled in a simulation. The program rounds outwards, then bounds the change on replacing each ideal row by its stored direction. To regenerate missing arrays in a separate directory, run `python3 -B symmetry/arrays.py --make --output .runs/generated`. Existing files are checked and preserved.
- `risk.py` bounds the trace using exact integer determinants and checks the separation of every competing class. It assumes the supplied arrays have first passed `arrays.py`.
- The tests reject malformed and mathematically false certificates. With NumPy installed they also compare the product recurrence with all exchanges in dimensions 3 through 6. With a C++17 compiler they check the native search against exhaustive singular values.

The winning reference values use the interval identity for consecutive frequencies and the earlier exact order-15 and prime Paley theorems. Those earlier results are inputs. For their original computations see [the cyclic checker](../design/check_cyclic.py) and [the Paley certificates](../orbits/). In the archive the references and permanent links to these papers are in the bibliography. The two projected arrays also use the established order-37 Paley lower bound.

## Repeat the optional search

Use the versions in `requirements.txt` for NumPy and SciPy. A C++17 compiler is needed only for the numerical search and one optional test. On macOS or Linux, a small replay of both search strategies is

~~~sh
mkdir -p .runs
c++ -std=c++17 -O3 -fPIC -shared symmetry/scan.cpp -o .runs/scan.so
c++ -std=c++17 -O3 symmetry/hunt.cpp -o .runs/hunt
python3 -B symmetry/optimize.py --library .runs/scan.so --dir .runs 11
python3 -B symmetry/hunt.py --exe .runs/hunt --dir .runs --budget 30 15
python3 -B symmetry/recordgen.py --runs .runs --output .runs/records 11 15
python3 -B -O symmetry/proof.py .runs/records/order-21.json .runs/records/order-29.json
python3 -B -O symmetry/second.py .runs/records/order-21.json .runs/records/order-29.json
~~~

For dimensions 11 through 14, `optimize.py` scans row sets up to translations and reflections. It proposes frequency weights by mixing tests for an inverse quadratic form. For dimensions 15 through 19, `hunt.py` tries equally spaced rows, then seeded samples with all completions of a prefix. Rerun with the same directory to resume. The attempt budget is cumulative per class. Increase it if any classes remain outstanding. Keep separate directories for independent searches. A different numerical library may produce different valid tests.

`recordgen.py` accepts dimensions 2 through 19. For dimensions up to 10 it reads the earlier cyclic records. It verifies the target inequality before writing any new record. It refuses to overwrite a different existing record. The published table may use a tighter ceiling than a new search achieves. Use the supplied records to reproduce the precise table.

## What Lean checks

From `lean` run

~~~sh
lake exe cache get
lake build
lake env lean ../symmetry/HarmonicCertificates.lean
~~~

The [additional file](HarmonicCertificates.lean) transfers a lower bound to transposed square blocks, expands a paired Gram identity, proves the upper bound from a list of strict tests and cancels row scalings in translated interpolation identities. It assumes the stated finite identities. The Fourier analysis, group classification, concrete interval calculations and statistical argument are written proofs.
