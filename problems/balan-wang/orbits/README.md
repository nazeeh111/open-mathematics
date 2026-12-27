# Improve and certify a real measurement array

Start with 2m−1 integer vectors in dimension m. Each row stands for its direction, scaled to unit length. Rational directions work too after clearing denominators separately in each row. The array must have **full spark**, meaning every choice of m rows is independent.

The optimizer applies one invertible linear map to the right and rescales each row. This keeps the input in its **projective class**. The upper certificate applies to every such change of the supplied array. It says nothing about unrelated arrays of that size.

| Goal | Program | What the score means |
| --- | --- | --- |
| Protect the worst possible pair of signals | `optimize.py` | Unit rows. A larger score means less amplification of adversarial errors. |
| Balance worst-case protection with sensitivity to typical noise | `floor.py` | Unit rows, with a lower bound on total measured energy in every unit signal direction. |
| Minimize distortion with orthonormal columns | `scaling.py` | Best score over positive row scalings followed by column orthonormalization. It uses a different normalization. |

Use Python 3.11 or later. The exact checks need only the standard library, except that the large Paley checks compile two C++17 programs. The optimizers and simulations use NumPy and SciPy. See `requirements.txt` for the tested versions. Run the commands in the problem directory or in **anc** inside the extracted archive. Keep the sibling `design` directory in place.

## A first calculation

```sh
python3 -B -O orbits/verify.py orbits/unit/random-3.json
python3 -B -O orbits/audit.py orbits/unit/random-3.json
python3 -B -O orbits/floor_cert.py orbits/floor/random-3.json
python3 -B -O orbits/floor_audit.py --sources orbits/unit --ratio 9/10 orbits/floor/random-3.json
```

The first two commands certify an improvement from about 0.033902 to 0.235078 for five sensors in three dimensions. The best score for the whole class is below 0.235078196369. With a lower energy bound of 1.5 the score is about 0.225159. At this measurement count the score is the optimal lower Lipschitz constant of the amplitude map with Euclidean distance modulo sign.

## Optimize new directions

A source file need only contain a `rows` array. This example has dimension two.

```json
{"rows":[[1,0],[0,1],[1,1]]}
```

Generate the examples into a fresh directory or supply your own file.

```sh
python3 -B orbits/examples.py --output .runs/inputs
python3 -B orbits/optimize.py .runs/inputs/random-5.json .runs/unit/random-5.json
python3 -B orbits/floor.py --ratio 9/10 --output .runs/floor .runs/inputs/random-5.json
python3 -B orbits/scaling.py --output .runs/scale .runs/inputs/random-5.json
python3 -B -O orbits/verify.py --source .runs/inputs/random-5.json .runs/unit/random-5.json
python3 -B -O orbits/floor_audit.py --sources .runs/inputs --ratio 9/10 .runs/floor/random-5.json
python3 -B -O orbits/scale_cert.py --sources .runs/inputs .runs/scale/random-5.json
```

The optional `--ratio` sets the fraction of the tight-frame energy n/m that must be available in every direction. It must lie strictly between 0 and 1. The default 9/10 is an experimental choice, separate from the theoretical threshold m/(m−1) in the paper.

Each program verifies a result before saving it and reads it back for another check. A matching file is rechecked and reused. A different input, precision or requested energy bound requires a new destination. A failed numerical search or a wide interval is inconclusive. The exact inequalities decide acceptance. Enumeration grows exponentially with dimension. Start small.

For the first two goals, multiply `rows` by `map` on the right and divide each resulting row by its Euclidean norm. For the third, multiply row i by the square root of `weights[i]`, then use any orthonormal basis for the resulting column space. Rounding outputs for fabrication requires a new verification.

## Verify the collection

```sh
python3 -B -O orbits/test_orbits.py
python3 -B -O orbits/verify.py orbits/unit/*.json
python3 -B -O orbits/audit.py orbits/unit/*.json
python3 -B -O orbits/rigidity.py orbits/unit/*.json
python3 -B -O orbits/scale_cert.py --sources orbits/unit orbits/scale/*.json
python3 -B -O orbits/scale_audit.py orbits/scale/*.json
python3 -B -O orbits/floor_cert.py orbits/floor/*.json
python3 -B -O orbits/floor_audit.py --sources orbits/unit --ratio 9/10 orbits/floor/*.json
python3 -B -O orbits/absolute.py
python3 -B -O orbits/paley_opt.py 5 13 17
python3 -B -O orbits/paley_opt.py 29 37 --dir .runs/paley
```

For 29 and 37 the checker recompiles the orbit coverage and cross-block tests and repeats the integer screen. It uses stored masks but independently validates their completeness and the gap to the other spectra. The prime 37 calculation checks 353,303 orbits covering 35,345,263,800 half sets. It can take much longer than the other examples.

### How to read the certificates

* In a unit or energy-constrained record, `after` gives [lower numerator, upper numerator, witness rows] for the returned score. Divide by `den`. The lower endpoint is strict, the upper inclusive. Row labels start at zero. `upper/den` is a separate strict upper bound on the best score in the class. A unit record also has `before` for the starting directions.
* Each contact is a row set, a positive mass and a test vector. For the energy-constrained case `full` contributes tests on all rows, `floor` is a numerator and denominator, and `dual_map` gives the possibly different representative used for the upper bound. Both endpoints of the Parseval interval `(lo/den,hi/den)` are strict.
* The first unit lower verifier uses row Gram matrices and shared integer determinants. The second uses column sums of rank-one matrices. They check the upper mixture by independently forming the rational matrix and testing positivity. The Parseval pair use column inequalities, absolute minor ratios and an independent row projection. The extra full-frame bound is checked independently too.
* `rigidity.py` checks a quadratic form on symmetric trace-zero matrices. It rounds down each row contribution to each entry on a grid of step 2⁻¹⁰⁰. In dimension d of this matrix space, subtracting nd grid units on the diagonal bounds the entire rounding error in operator norm. The resulting gap bounds the relative spread of the extreme eigenvalues of the metric taking the trial representative to an optimum.
* `absolute.py` exercises the one-pivot comparison on 32,768 mixed-sign examples of size two and 500 larger cases. The mathematical guarantee follows from the proof.

## Compare reconstruction in noise

The labels `random`, `fourier`, `paley` and `free` distinguish rounded Gaussian draws, rounded real harmonic frames, a rounded tight Paley frame and earlier unrestricted numerical designs. The integer directions in the certificates specify the inputs exactly. The command `python3 orbits/examples.py` checks their regeneration on the tested numerical stack. Trigonometric rounding may differ across systems.

The preliminary three-design run suggested the additional energy constraint. The second comparison used fresh draws and fixed that constraint before evaluating them. Run the following in Bash.

```bash
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
python3 -B orbits/noise.py --dir .runs/explore \
  orbits/unit/{random-3,random-4,fourier-4,random-5,fourier-5,random-6,random-7,fourier-7,paley-7}.json > exploration-new.csv
python3 -B orbits/noise.py --floor-dir orbits/floor --seed 928317 --dir .runs/compare \
  orbits/unit/{random-3,random-4,fourier-4,random-5,fourier-5,random-6,random-7,paley-7,fourier-7}.json > comparison-new.csv
```

The reference tables are `exploration.csv` and `comparison.csv`. Each row summarizes 64 batches of 512 trials. Increase `--blocks` to extend a run in the same directory. To try a short test use `--blocks 2 --count 16` in a separate directory. Every completed batch stores its settings, the inputs' hashes, the errors and a checksum. On reuse the program rechecks these, the pointwise error bound up to floating-point tolerance, and the first and most erroneous trials for each design and level. An independent full replay requires an empty directory.

RMS is the square root of mean squared distance up to sign. Differences in mean squared error subtract the original, metric-only or balanced result as indicated by the column. The corresponding standard errors use paired batch means. The same signals and noise are used across designs at each dimension. These simulations evaluate a specified estimator under a particular error law. They give no experimental evidence about physical sensors.
