# Do determinant weights protect noisy signals?

Each row of a matrix is a sensor. Choose its gain, then change the signal coordinates so that the columns are orthonormal. This **Parseval normalization** fixes the total energy of the linear readings. We first maximize the smallest squared determinant among all square blocks of rows. We then ask what happens to signal separation. Smaller worst-case separation means more amplification of adversarial errors.

The [paper](../tilt.pdf) proves a comparison that holds for every design, constructs sharp families and gives two different reconstruction guarantees on the same seven sensors. The full Balan–Wang exponential question remains open.

Labels in these programs start at zero. Run the examples in the directory containing `tilt/`, or from `anc/` in the extracted archive. The exact verifiers use Python 3.11 or later with the standard library. The numerical optimizer and simulations also need NumPy and SciPy. The [version list](../requirements.txt) records the environment used for the published data.

## Check one example

```sh
python3 -B -O tilt/check.py tilt/records/random-4.json --source orbits/unit/random-4.json --digits 14
python3 -B -O tilt/performance.py
```

The first command checks 35 nonzero minors, both endpoints of the worst-block score and the bound on every optimal choice of weights. A reported witness suffices for the stated upper bound. Other blocks can have still smaller scores in the same interval.

The second command checks a performance reversal. The stability-oriented weights from [the previous optimization](../orbits/scale/random-4.json) give a worst-case score more than 1.1534 times the score for any volume optimizer after setting the largest row length to one. Under the bounded-error assumptions this amounts to about 13.30% lower minimax error. Under a uniform unit signal and clipped Gaussian amplitude noise, the volume optimum instead gives smaller expected squared error for sufficiently small positive noise. The paper proves the comparison for every standard deviation through $10^{-12}$. A version with a weaker margin covers all designs within one part per million of optimal squared minimum volume.

## Choose gains for new directions

Supply a JSON object with `rows`, an array of $n>m\ge2$ integer row vectors of length $m$. Each choice of $m$ rows must be independent. Clear rational denominators first and save the resulting rows. Weights are relative to these exact rows. The solver enumerates all $\binom nm$ blocks.

```sh
mkdir -p .runs
python3 -B -O tilt/optimize.py orbits/unit/random-4.json .runs/first.json --digits 14
python3 -B -O tilt/optimize.py orbits/unit/random-4.json .runs/finer.json --start .runs/first.json --digits 15
python3 -B -O tilt/check.py .runs/finer.json --source orbits/unit/random-4.json --digits 15
```

Apply the **square root** of each positive integer weight to its original row before orthonormalizing the columns. Multiplying all weights by the same positive constant has no effect. To obtain the second normalization in the paper, divide the resulting matrix by its largest row length. Replacing each row by a unit vector separately would change the design.

The search first solves a numerical constrained problem. It then refines the proposed active constraints and their masses. With `--start` it validates the earlier certificate against the input, uses its weights and retains the better verified relative guarantee. Use a fresh output path and choose `--digits` large enough to distinguish a positive lower endpoint. The allowed range is 1 through 75. This controls the score bracket. The volume shortfall depends on the proposed weights and dual masses. Use `--steps` to change the limit on numerical refinement. There is no promised convergence rate. A stalled search may give a weak certificate. Floating point choices and exact output weights can vary with the solver installation.

The checker reads the proposed `weights`, a starting `weak` block and a `dual` list of distinct blocks with positive integer masses. It normalizes these masses to a distribution and computes the exact residual needed to match the sensor inclusion probabilities. That residual enters an upper bound on the best attainable minimum volume. It also bounds the change in the column space for any design attaining at least the trial objective. The score under the row cap is a separate quantity. A large upper bound alone does not guarantee good reconstruction.

## Generate a sharp family

```sh
python3 -B -O tilt/family.py 3 1000000000000 0 --check
python3 -B -O tilt/family.py 3 100 1 --write .runs/changed.json --check
```

The three positional arguments are $k$, an integer $b\ge2$ and a step $j$ from zero through $k-2$. The family has $2k+1$ sensors in dimension $k+1$ and parameter $t=b^{-k}$. In the complementary array, the multiplier on the positive nodes is $b^j$. The output rows span the corresponding plane in the desired dimension. Orthonormalize their columns. The endpoint $j=0$ protects the stability order. The endpoint $j=k-2$ protects the order of the minimum squared volume. Neither exponent comparison asserts a finite-parameter optimum for these integer rows.

`--check` enumerates the complementary minors and reports the global ratio $D$ and largest one-row ratio $K$. Without `--write` it runs by default. With `--write` use a new path. At very small $t$ exact integers are essential. These examples exhibit instability at a fixed dimension and should not be interpreted as stable devices.

## Reproduce the reported comparisons

```sh
python3 -B -O -m unittest discover -s tilt
python3 -B -O tilt/compare.py
python3 -B -O tilt/audit.py
python3 -B -O tilt/check_tables.py
python3 -B -O tilt/noise.py
python3 -B -O tilt/noise_check.py
```

- [compare.py](compare.py) checks all 13 [records](records/) and the alternative weights. It prints [comparison.csv](comparison.csv). Lower bounds round down, upper bounds round up. The last two columns certify a ratio for the alternative versus every volume optimizer. Accuracy in bits is the largest integer up to 120 for which the certified relative shortfall is at most two to the negative of that integer.
- [audit.py](audit.py) checks the saved comparison using exterior products and polynomial coefficients. It does not import the first checker. It is written for the supplied table and its precision.
- [noise.py](noise.py) prints the 20 simulation rows in [noise.csv](noise.csv). The difference is alternative minus volume trial in squared signal error. Its standard error uses the paired observations. [noise_check.py](noise_check.py) repeats the experiment with a different matrix decomposition and residual calculation. The simulation does not extend the proved noise range.
- [Volume.lean](Volume.lean) verifies 12 finite statements. In a full checkout run `python3 -B -O replay.py lean` with the pinned Lean package prepared. In an extracted source archive, from `anc/lean` build the local package and `Mathlib.Analysis.SpecialFunctions.Log.Basic`, then run `lake env lean ../tilt/Volume.lean`. The module assumes the stated geometric and probability identities where used. The paper contains the analytic proofs.
