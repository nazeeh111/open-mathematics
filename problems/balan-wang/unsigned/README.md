# How to check and design measurement spaces

An array has one row per sensor. A sensor reports the magnitude of its inner product with the signal. At seven sensors for a four-dimensional signal, any four readings may determine how close two sets of data can be. This directory gives exact certificates for two ways of choosing the sensors. It also recovers measurement spaces from tables of rounded volumes and includes an optional search for nested spaces.

The exponential question in growing dimension remains open. Every numerical guarantee here has a specific number of rows and a specified normalization.

## Start with one example

Use Python 3.11 or newer. Run the commands from this directory, either in the repository or under `anc/unsigned` in the source archive. Keep its sibling folders `four`, `certificates` and `lean`. Only the search and noise experiments require extra Python packages.

```sh
python3 -B -O blocks.py lifts/block4.json
python3 -B -O audit.py lifts/block4.json --table tables/block4.json
```

Both programs test all 35 four-row blocks. The recovered array, **after orthonormalizing its columns**, has a score strictly greater than 0.129900784312 and at most 0.129900784313. The two programs use different exact calculations. The first eliminates entries in a column Gram matrix. The second constructs a rational orthogonal projector, checks its symmetry, trace and idempotence, and works with its row submatrices.

The second command also checks all 105 four-label tests on the rounded volume table and compares the resulting single-row replacement ratios. To recover and certify the directions yourself, use a fresh output directory.

```sh
mkdir -p run
python3 -B -O table.py ../certificates/frames/m4.json run/input.json --bits 19
python3 -B -O lift.py run/input.json --out run/directions.json
python3 -B -O blocks.py run/directions.json --make run/score.json
python3 -B -O audit.py run/score.json --table run/input.json
```

The legacy `bw-direction-v1` input stores integer row directions. This example uses the displayed integers exactly and infers the rank from their width. It does not apply the original certificate's separate row normalizations. For a custom table input supply an object with `rows` and an explicit `rank`, for example `{"rows":[[1,0],[0,1],[1,1],[2,-1]],"rank":2}`.

The generated score file should agree with `lifts/block4.json`. Existing results must agree before a command will reuse them. A smaller bit count may fail the sufficient error test. That outcome makes no claim about whether a good design exists.

## Read the files

A single-rank table assigns a positive integer to each subset of the stated size, in Python `itertools.combinations(range(n), rank)` order. The example in Figure 1 is

```json
{"version":"absolute-1","n":4,"rank":2,"layers":{"2":[1,1,1,1,2,3]}}
```

The values belong to the pairs 01, 02, 03, 12, 13 and 23. With the first two rows fixed to the identity and the third equal to $(1,1)$, the fourth row must be $(2,-1)$ up to the sign choices in the paper. The last area is 3. Choosing $(2,1)$ would give area 1.

A **flag** is a sequence of nested subspaces, one of each dimension. With `"rank":"flag"`, supply a layer at every size from 0 through `n`, including the two singleton lists at the ends. Scaling each layer by its own positive factor leaves the tests unchanged. The flag reconstruction needs at least five labels. See Section 3 for the four-label exception. A single-rank reconstruction needs $2\le m\le n-2$.

- `table.py` computes absolute minors of integer rows, removes their common factor in each layer and optionally drops all but the top significant bits.
- `lift.py` checks the maximum adjacent ratio $K$, the largest relative defect and the sufficient tolerance. Its `floor` is a conservative lower bound $1/(3nK)$. Ratios compare two minors of the same size differing by one row. The lift chooses signs, assembles compatible spaces and returns orthogonal integer column directions.
- `blocks.py` takes integer rows and a rank. The score is for the column space with an orthonormal basis. A flag uses every nonempty prefix of columns and every row set of matching size, in total $2^n-1$ blocks. A single rank uses all $\binom{n}{m}$ square blocks. A verified record means `lo/den < score <= hi/den`. Its `witness` lists the zero-based rows establishing the upper bound. Use a larger `--den` when a very small positive score cannot be resolved.
- `audit.py` reads a score independently. With `--table` it also recomputes the input tests by unions of index sets and checks the recovered adjacent ratios by expansion of determinants. It uses the proof's conservative error bound $Gh/(1/G-h)$ with $G=2nK$, $h=3n^2 K\delta$ for one layer or $h=6n^2 K(30K^4\varepsilon)$ for a flag. Here $\delta$ and $\varepsilon$ are the respective worst local errors. Its comparison requires the rounded lower endpoint to certify the floor directly.

For large real examples, keep the JSON integers exact. The bundled readers use decimal conversion for arbitrarily long integer tokens within available memory and the decimal library's limits. They leave the process-wide digit limit unchanged. A table with short entries can lead to thousands of digits after projection. Use the supplied readers on trusted local data. The exclusive output writer requires a filesystem with hard links. Rerun with a fresh destination if an older program left a damaged file.

For numerical use, divide each column of a **lift** by its length. For large integers scale before converting to a floating-point array. For a general integer flag, a QR factorization keeps the prefix spaces. Use the integer checkers for all guarantees.

```python
from pathlib import Path
import numpy as np

from records import read_file
rows = read_file(Path("lifts/block4.json"))["rows"]
columns = []
for col in zip(*rows, strict=True):
    size = max(map(abs, col))
    v = np.array([x / size for x in col])
    columns.append(v / np.linalg.norm(v))
Q = np.column_stack(columns)
print(np.linalg.norm(Q.T @ Q - np.eye(Q.shape[1])))
A = Q / np.linalg.norm(Q, axis=1).max()
```

The last step applies one common scale to achieve maximum row length one. It can only increase the ideal score. Normalizing individual rows changes the space. This explains why the recovered four-column example has a different score from the optimal seven-sensor array.

## Verify the seven-row results

```sh
python3 -B -O four_bound.py
python3 -B -O chart.py
python3 -B -O endpoint.py
python3 -B -O sensitivity.py
python3 -B -O risk_bounds.py
python3 -B -O harmonic.py
```

| Question | Evidence |
|---|---|
| How small can the largest adjacent volume ratio be? | `four_bound.py` enumerates 908 normalized sign patterns in 11 classes. It checks all inequalities selected in `dual.json` in exact arithmetic. The answer is between 3.0204817747156 and 3.0204817747157. |
| Does the displayed optimizer realize the table? | `chart.py` checks the explicit matrix by polynomial arithmetic and the 16 extremal directed replacements. |
| With that ratio fixed, how large can the amplitude separation constant be? | `endpoint.py` proves existence by an interval contraction and verifies primal and dual inequalities. The constrained optimum is between 0.17476616349807 and 0.17476616349808. The comparison uses the previously certified class 6 optimizer. |
| What happens if a small logarithmic relaxation is allowed? | `sensitivity.py` checks the supporting inequality, tangent equations and the one-sided slope of the normalized improvement, between 8.9351955488 and 8.9351955489. See Theorem 6.1 for the precise normalization. |
| Is the error ordering rigorous at positive noise? | `risk_bounds.py` checks constants in the proof of Theorem 7.1. For $0<\sigma\le0.0007$ the difference in mean squared error exceeds $0.001\sigma^2$ in favor of the maximum-score design under the stated model. |

The harmonic comparison is also rigorous. The harmonic array has lower worst-case separation, between 0.148052558062 and 0.148052558063, but its expected squared error is lower than that of the maximum-score array by more than $0.001\sigma^2$ for $0<\sigma\le0.0006$. The leading average-error coefficient is minimal for every unit-row tight array.

The interval programs use integer endpoints and explicit outward rounding. The paper supplies the deductions from the finite checks. The Lean supplement covers four lemmas, including rectangle signs. It does not formalize the whole argument.

## Reproduce Tables 1 and 2 and Figure 6

The endpoint and risk programs above give the design comparisons. The following commands reproduce the rounded examples, benchmark, and all 14 stored score brackets.

```sh
python3 -B -O examples.py
python3 -B -O examples.py --benchmark
python3 -B -O blocks.py flags/*.json lifts/*.json
python3 -B -O audit.py flags/*.json lifts/*.json
for key in block4 block5 block6 flag5 flag6 flag7
do
  python3 -B -O audit.py "lifts/$key.json" --table "tables/$key.json"
done
python3 -B -O -m unittest discover -s . -p 'test_unsigned.py'
```

Benchmark entries are strict lower endpoints in units of $10^{-12}$. The random median uses nine independently seeded integer matrices per size. Vandermonde rows use nodes 0 through $n-1$. Every score is for the complete flag. These figures cannot be read as optima for the critical phase retrieval problem.

## Optional numerical search

In a virtual environment install `../requirements.txt`. The search parameterizes orthogonal changes by a skew-symmetric matrix. A constrained local solver maximizes a common lower bound. Each start has its own checkpoint. Rerunning a range rechecks its settings, starting score, orthogonality and final score. Use a separate directory for a different seed or limit. The exclusive stop index lets a run be extended. Use a new export directory when the winning matrix may change.

```sh
python3 -B forge.py 3 --dir run/search --stop 14 --export run/best
python3 -B forge.py 4 5 6 7 --dir run/search --stop 80 --export run/best
python3 -B forge.py 8 9 10 --dir run/search --stop 16 --export run/best
```

The starts use seed 12370004, at most 160 iterations, a cosine basis at index zero and orthogonalized Gaussian draws thereafter. Selected indices at sizes 3 through 10 were 3, 75, 37, 73, 71, 4, 13 and 10. Linear algebra libraries can change a search trajectory. Every exported integer matrix is rounded at scale $10^{13}$ and checked by both exact programs. The solver's convergence flag has no role in the bound. Exhaustive verification costs grow exponentially.

## Optional paired experiment for Figure 5

```sh
python3 -B trials.py --dir run/noise --csv comparison.csv
python3 -B trials_audit.py comparison.csv
```

Each signal is uniform on the unit sphere in four dimensions. Each amplitude receives independent Gaussian noise of standard deviation $\sigma/2$ and is clipped below at zero. Reconstruction minimizes the full amplitude residual over all real signals. The error is squared Euclidean distance up to global sign. All four arrays share each draw. Means and paired differences are divided by $\sigma^2$.

The primary run uses 16 resumable blocks of 4,096 draws and all 64 sign choices up to global sign. The audit regenerates the draws, maximizes projection energy with the opposite sign fixed, and solves normal equations. Both compare with the stored means and standard errors to absolute tolerance $10^{-7}$. Their floating-point results describe this model and estimator only. At the lowest simulated noise the harmonic array has a smaller estimated average error than both optima. At the three largest levels the two optimized arrays differ by less than two estimated standard errors. No physical hardware was tested.

## Lean

With Lean 4.19.0 and the pinned dependencies available, run from this directory

```sh
cd ../lean
lake build
lake env lean ../unsigned/Unsigned.lean
```

The first three reports use only `propext`, `Classical.choice` and `Quot.sound`. The rectangle assembly needs no axioms. In the repository, `python3 -B replay.py lean` from the parent of this directory validates all pinned reports.
