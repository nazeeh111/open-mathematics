# Designing and checking real measurement frames

Use the problem directory as the working directory. In the article source archive, start in `anc/`. For numerical search use Python 3.12, NumPy and SciPy. The short examples below run without a GPU. The accelerated methods build local C++17 sources with `c++` or the compiler named by `CXX`. Use a compiler with signed 128-bit integers. The accelerated optimizer also needs shared-library support.

## From proposals to exact bounds

```sh
python3 -B design/search.py 4 --kind tight --dir .runs/start
python3 -B design/export.py .runs/start/m4-tight-0.json .runs/frame.json
python3 -B -O design/certify.py .runs/frame.json
python3 -B -O design/independent.py .runs/frame.json
python3 -B -O design/check_cyclic.py certificates/cyclic/cyclic-4.json
python3 -B -O design/check_balance.py certificates/tight/m4.json
```

The label `tight` in the first command is an initialization by row-normalized QR. The resulting rows have unit length. Tightness requires its own constraints. The smooth optimizer successively sharpens a soft minimum, then polishes the smallest singular value with constraints on active blocks. Use `--kind gaussian` for independent unit directions drawn by normalizing Gaussian rows. A custom starting array can be supplied to `export.py` or `active.py` in a JSON object with a `matrix` field, with one list of real numbers per row.

Rerun searches using their existing working directory to resume. Settings and the last score are checked before continuing. Keep separate directories for different input data, algorithms or seeds. Search checkpoints contain floating-point proposals. For a finished candidate the proof comes from replay of the certificate.

### Integer directions

A `bw-direction-v1` record gives nonzero integer rows $X_i$, a list of zero-based witness indices and three integers `lo`, `hi` and `den`. The represented sensing row is $A_i=X_i/\|X_i\|_2$. If verification passes then

$$
  \mathrm{lo}/\mathrm{den}<\omega(A)\le \mathrm{hi}/\mathrm{den}.
$$

For each $m$-subset, strict positivity above $a/d$ is positive definiteness of
$d^2 X_B X_B^\top-a^2\operatorname{diag}(\|X_i\|^2:i\in B)$. The primary checker uses a fraction-free determinant recursion sharing prefixes and separately tests the upper witness by rational elimination. `independent.py` instead forms the column Gram matrix after clearing all row denominators and independently tests every subset using integer row operations. Both need only Python. The column calculation can take hours for the largest records.

### Balanced designs

A `bw-balanced-v1` record represents the exactly balanced column space of an integer matrix $X$. With $P$ the projection onto the rescaled space, the row Gram matrix is $(n/m)P$ with constant diagonal one. The stored integers initialize the balancing calculation. Simply normalizing these rows does not in general give this Gram matrix. `balance.realize` computes a floating-point representative. `check_balance.py` proves the radius and Hessian gap inequalities for the log determinant, then verifies conservative bounds on all principal blocks at that radius as in the article.

### Fast search and replay

```sh
python3 -B design/active.py certificates/elliptic/grid-10.json --tight --wide --steps 55 --dir .runs/wide
python3 -B design/active.py .runs/wide/candidate-55.json --steps 260 --dir .runs/free
python3 -B design/active.py certificates/elliptic/grid-10.json --tight --steps 220 --dir .runs/balanced
python3 -B -O design/accelerate.py --sanitize certificates/frames/*.json certificates/tight/*.json
```

The three searches describe the dimension-ten example. The last stopped early at step 178 on the reference machine. Use the emitted filename if a search stops early. The floating-point threshold screen and the dual active set direction finder guide the search. The integer Schur test is separate. At every elimination it rounds downward in positive semidefinite order, returning unresolved prefixes to exact rational arithmetic. A failed test at a rounded pivot is inconclusive by itself. Counts include all completions. An excessive number of unresolved blocks stops the accelerated check. Use the ordinary exact checker in that case. Omit `--sanitize` on compilers without the undefined behavior sanitizer.

## Other designs

```sh
python3 -B design/cyclic.py 4 5 --dir .runs/cyclic
python3 -B -O design/check_cyclic.py certificates/cyclic/*.json
python3 -B design/reduce.py certificates/cyclic/cyclic-7.json --refine 6 --limit 5 --dir .runs/from7
python3 -B design/reduce.py certificates/cyclic/cyclic-9.json --refine 8 --limit 8 --dir .runs/from9
python3 -B design/tight_search.py certificates/frames/m4.json --dir .runs/tight
python3 -B -O design/check_paley.py certificates/paley/p*.json
python3 -B -O design/replay_paley.py 29 37
```

The cyclic calculation covers every real cyclic column space in the indicated dimension, allowing arbitrary bases. It reduces to a finite list of mode supports and a continuous choice of nonnegative weights on each support. The verifier checks the support orbits, rational trigonometric enclosures, the lower example and upper inequalities from all dual cuts. Failure to produce a bracket by optimization says nothing about an upper bound. The descent algorithm contracts one row by projection and discards another. The independent directions and the exactly balanced designs must be certified separately.

The small Paley examples use exact orbit and characteristic polynomial checks. The last command rebuilds both integer programs. It verifies the supplied orbit representatives by distinctness and coverage and recomputes the spectral screen before the exact final tests. The larger record can take substantial time. To regenerate the representatives add `--scan` with the same working directory to resume. The representatives are inputs, so regeneration is optional.

## Benchmarks and simulations

```sh
python3 -B -O -m unittest discover -s design
python3 -B design/bench.py
python3 -B design/multistart.py
python3 -B design/experiment.py
python3 -B design/ensemble.py
python3 -B design/summary.py .runs/ensemble/ensemble.csv
python3 -B design/paired.py
python3 -B design/risk.py certificates/frames/m7.json certificates/tight/m7.json
```

The defaults reproduce the protocols in the article. Use `--dimensions 4` for a short trial of the five scripts that accept dimension lists. The CSVs in `data/` are reference outputs. The optimizers are sensitive to rounding, numerical library versions and coordinate choices. When comparing scores use the supplied exact brackets. The statistical columns depend on the random model. They give no physical noise calibration.

* `benchmark.csv` compares 32 spherical starts, real Vandermonde and harmonic rows, equal residue weights and Paley–Seidel where available, and the cyclic and chosen design intervals.
* `multistart.csv` lists seven starts per dimension for $2\le m\le8$, including each refinement stage.
* `noise.csv` uses one fixed instance per method. `ensemble.csv` and `summary.csv` use replicated frames with common signals and noise, including both common Gaussian rescaling and rowwise normalization.
* `paired.csv` compares fixed harmonic, free and exactly balanced designs using 64 batches of 512 independent signals in each dimension. Each row uses independent additive Gaussian amplitudes with standard deviation $\sigma/\sqrt m$ followed by clipping. The same input and noise are shared across designs. The standard error comes from paired differences of batch mean squared errors.
* `risk.py` evaluates the first two nonzero coefficients of the small-noise expansion in the per-coordinate standard deviation. The least-squares decoder enumerates signs modulo global reversal. The simulations use floating point, including for the representations of exact tight frames.
