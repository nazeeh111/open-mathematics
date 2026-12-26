# Sensing errors and knowledge of the measured directions

The [Gaussian perturbation theorem](../smoothing.pdf) concerns changes to the rows themselves. The study below asks two different finite questions. How much did the worst-block score change in a simulated calibration experiment? How well does a global least-squares decoder recover uniform unit signals with the realized rows or with the nominal rows?

## Reproduce the checks

Start in the problem directory. The exact bracket verifier uses Python 3.11 or later with a C++17 compiler supporting signed 128-bit integers. Use `--python-only` for the slower standard-library calculation. The simulation requires the [pinned numerical packages](../requirements.txt) and a C++17 compiler.

```sh
python3 -B -O calibration/verify.py --sanitize
python3 -B calibration/run.py --directory .runs/calibration
python3 -B calibration/run.py --directory .runs/calibration --retest
```

The verifier checks that all 486 expected [records](frames.jsonl) are present once, then checks both ends of every interval. For each record the sensing rows are the stored integer vectors normalized to unit length. The bounds are strict below and inclusive above. The exact rational endpoints for the sample median are the medians of the corresponding endpoints, averaging the two middle entries when the sample size is even. The rounding in the table is for readability.

The simulator writes a checkpoint for each block, method and perturbation scale. Each is saved after integer verification. Reusing a directory checks the relevant settings, re-creates the specified directions, verifies the bounds and compares the first trial before reusing the saved errors. The `--retest` option compares all signal errors. Use a separate directory for a different study. The final `frames.jsonl` and `signals.csv` are compared to any existing summaries in that directory. The stored files in `calibration/` are reference outputs. A new run may differ at the last digits across platforms.

## Fixed experiment

At each dimension $m=4,7,10$ there are 32 independent pseudorandom blocks. The seed sequence is `[218131,m,block]` with block indices starting at zero. Each block first draws a $(2m-1)\times m$ standard normal matrix $G$. We use the same $G$ for both nominal arrays $A$ and both perturbation scales $\tau$.

* The design is the [certified integer direction array](../certificates/frames/) of that dimension. The harmonic baseline uses consecutive frequencies, rounded as below.
* Exponent 0 denotes no change. Exponents 1 and 2 correspond to $A+m^{-1}G/\sqrt m$ and $A+m^{-2}G/\sqrt m$ respectively. Exponent $-1$ is a control using just $G/\sqrt m$.
* For changed rows and the control, normalize each row, multiply by $10^{11}$, round each coordinate to the nearest integer, then interpret the integer row as a unit direction. The unchanged nominal direction records are included just once. The unrounded continuous random variables in the limiting theorem are distinct from these finite records.

| $m$ | Nominal array | Original $\omega$ | Median at $1/m^2$ | Median at $1/m$ | Gaussian control median |
| ---: | --- | ---: | ---: | ---: | ---: |
| 4 | Design | 0.184525 | 0.136674 | 0.0249516 | 0.0110435 |
| 4 | Harmonic | 0.148053 | 0.104673 | 0.0285781 | 0.0110435 |
| 7 | Design | 0.0540810 | 0.0334369 | 0.000251293 | 0.0000697551 |
| 7 | Harmonic | 0.00675891 | 0.000219152 | 0.000114237 | 0.0000697551 |
| 10 | Design | 0.00189213 | 0.00000335976 | 0.00000131869 | 0.00000133431 |
| 10 | Harmonic | 0.000254254 | 0.000000874452 | 0.00000101377 | 0.00000133431 |

Even the order of the two designs changes in dimension four at the larger perturbation. In dimension ten the perturbed design at $1/m$ and the Gaussian control have close sample medians. None of the medians estimates an asymptotic base.

## What was known at reconstruction time

At $m=4,7$ each block also draws 256 uniform unit signals $x$ and 256 independent standard Gaussian noise vectors $g$, shared across all methods and perturbation scales in that block. The measured data are

$$ y=(|B x|+0.05\,g/\sqrt m)_+, $$

where $B$ is the realized unit-row array. The decoder enumerates every sign choice up to common reversal, then returns the amplitude least-squares estimate using either $B$ (known) or $A$ (nominal). The Euclidean reconstruction error is minimized over global sign. The [summary](signals.csv) uses the root of the mean squared error, the median, the 95th percentile and the number of errors exceeding 0.2. For nominal decoding it also gives the mean increase in squared error relative to known decoding and its standard error across the 32 paired block differences. Signals that share a perturbed array do not constitute independent calibration experiments.

For the dimension-seven design at $\tau=1/7$, the RMS errors were 0.04018 with the realized rows and 0.16564 with the original rows. The paired increase in mean squared error was 0.02582 with standard error 0.00181. Out of 8192 signals, zero and 723 respectively had error above 0.2. The harmonic baseline gave RMS 0.04887 and 0.27937 under the same two information conditions. These outcomes describe the fixed simulation, including its noise level, signal law and decoder. No real calibration data, photon statistics or hardware measurements enter the comparison.

For a nominal decoder, model mismatch contributes to the deterministic error budget since $\| |B x|-|A x| \|_2\le\|B-A\|_2\|x\|_2$. The [recovery theorems](../recovery.pdf) then apply with the combined error. Average error need not track the least singular value of the worst row set.
