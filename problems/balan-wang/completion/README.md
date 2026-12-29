# Where should the replacement sensor point?

Keep every working sensor in place and choose one new direction. Each sensor reports the magnitude of its inner product with a real signal.

For seven sensors in four dimensions, the [paper](../completion.pdf) gives an example in which the best replacement raises the worst-case separation from **0.01678 to 0.05872**. The same replacement reduces the leading mean squared error by **8.13%** under the paper's Gaussian model. These are properties of the specified mathematical example. The paper also gives a finite-noise inequality and reports paired simulations. There are no hardware measurements.

## Two scores for the same sensor

*All blocks* measures the worst set of four sensors. *Including the new row* measures only sets of four that use the replacement. If the first six sensors already have a weak block, omitting the new row gives an upper bound that holds for every replacement.

| Seventh sensor in the example | Including the new row | All blocks | Leading error coefficient |
| --- | ---: | ---: | ---: |
| Original | 0.01678 | 0.01678 | 0.70748 |
| Optimized on new blocks | 0.11288 | 0.05872 | 1.12408 |
| Joint choice | 0.05872 | 0.05872 | 0.64998 |

Larger scores protect separation. Smaller error coefficients improve the small-noise limit. For the last row of the table, normalize the following integer vector separately from the six rows in [random4.json.gz](certificates/random4.json.gz). The exact optimum for the error coefficient among all lines attaining the best separation is unique. The rounded direction below retains the exact optimal separation and differs from the minimum coefficient by less than $10^{-10}$.

```text
-549550154884214  191814165963000  -509826677790760  -633465635702122
```

## Verify the results

Run these commands from the directory containing this guide. The two readers, the optimum proof and the positive-noise bound use the Python standard library. Python 3.11 or later works.

```sh
python3 -B -O verify.py certificates/*.json.gz
python3 -B -O audit.py certificates/*.json.gz
python3 -B -O optimal.py
python3 -B -O finite.py
python3 -B -O tilt.py
python3 -B -O cap.py
python3 -B -O check_aim.py aimed.json
python3 -B -O printed.py
```

In an extracted source archive work from `anc/completion` and give `../../completion.tex` to `printed.py`. The archive includes the fixed-point arithmetic used by the interval proofs. The table checker compares the LaTeX with the three CSV files. Run the experiment checks below to verify the files themselves.

The 11 signed searches in dimensions three through five have **624 terminal cases**. A certificate covers a continuum of possible directions. Each terminal case gives a list of integer vectors whose inequalities, when summed, contradict the existence of an improving unit sensor with the signs on that path. The readers check that the paths cover every sign choice up to a simultaneous reversal.

- [verify.py](verify.py) checks shifted Gram pivots, determinant signs and every terminal sum from the root.
- [audit.py](audit.py) reconstructs the result from the leaves, using exact characteristic coefficients, cofactors and rational quadratic forms.
- [optimal.py](optimal.py) isolates the four-dimensional optimum in a cube of radius $10^{-32}$ and applies a global comparison using two active blocks. This proof is specific to the example.
- [finite.py](finite.py) bounds the expected error of the original and rounded joint designs. For $0<\sigma\le0.005$ the difference in expected squared errors, original minus joint, is greater than $0.015\sigma^2$. It checks the one-sided bounds for clipping, sign mistakes and their intersections.
- [Gap.lean](Gap.lean) proves the equivalence between the exponential conjecture and the product test in Section 2 using squared quantities. In `Gap A x p`, $p$ is a lower bound for the **squared** distance to each hyperplane. The theorem `equivalence` proves each conjectural bound assuming the other. Both remain open. From the built Lean directory run `lake env lean ../completion/Gap.lean`.
- [OneRow.lean](OneRow.lean) checks the oriented inequality and the soundness of the real leaf, split and root implications. It does not implement a JSON reader or prove the analytic estimates. With the [pinned project](../lean/) built, run `cd ../lean` and `lake env lean ../completion/OneRow.lean`.

## Allow for pointing error

For these six fixed sensors we can also require the best possible worst-case score and a leading error coefficient of at most $2/3$. To keep both conditions when the seventh row is aimed imperfectly, normalize one of the following vectors.

| Intended direction | Angular error allowed in every direction |
| --- | ---: |
| $(5,0,4,5)$ | About $1.35^\circ$ |
| $(614796843,-15574578,485012017,621727929)$ | About $1.94^\circ$ |

The largest chord radius over all centers lies strictly between 0.033932648412 and 0.033932648413. The second vector guarantees a chord radius of at least 0.03393264. A chord radius $r$ corresponds to angle $2\arcsin(r/2)$. [tilt.py](tilt.py) verifies the unique best line and the three exclusions. [cap.py](cap.py) checks the two practical choices and one witness just beyond the limit for the simple choice. The finite-noise comparison above applies specifically to the rounded joint choice. The pointing tolerances hold for the stated geometric model with the other six directions fixed.

To search for a robust direction for another set of $2d-2$ fixed sensors, choose a score floor below the old score, a ceiling on $J$ and a chord resolution. The following example uses the six fixed rows and a rational floor just below the old score. Run in a new directory for outputs or choose fresh filenames.

```sh
python3 -B aim.py certificates/random4.json.gz aimed.json --level 0.058716246 --risk 2/3 --scale 10000000
python3 -B -O check_aim.py aimed.json
python3 -B -O cap.py aimed.json --level 0.058716246 --risk 2/3 --radius 0.0339325
```

An [example certificate](aimed.json) brackets the best chord radius between 0.0339325 and 0.0339328 for these rational thresholds. [aim.py](aim.py) searches the sign regions for the largest cap, then [check_aim.py](check_aim.py) verifies a rational interval for its radius, using the geometry in Section 9. The general search expects a positive achievable tolerance and a risk form with one positive and $d-1$ negative eigenvalues. With poorly conditioned data or overly fine resolution it may fail without a certificate. The test of a proposed center by [cap.py](cap.py) also works outside this signature condition. For your own input it checks the old blocks as well as the blocks using the new sensor. The supplied examples use slightly stricter thresholds on the new blocks alone to establish equality at the old score. A failed test returns a checked direction if one was found. An undecided bisection means neither feasibility nor failure was proved.

## Optimize your own direction

Both the pointing search and the replacement search require NumPy and SciPy. From this directory install the versions in [requirements.txt](../requirements.txt) in a suitable environment. Save your input as JSON with `fixed` and `initial` entries. Each vector is a nonzero list of $d$ integers and is divided by its own length. Use at least $d$ fixed rows. The starting row is the sensor you can replace.

```json
{"fixed":[[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]],"initial":[1,2,4]}
```

For this three-dimensional example, save the JSON as `simplex.json`. A stored certificate also works as an input file.

```sh
python3 -B complete.py simplex.json replacement.json
python3 -B verify.py replacement.json
python3 -B audit.py replacement.json
python3 -B complete.py certificates/random4.json.gz all.json
python3 -B complete.py certificates/random4.json.gz including.json.gz --goal including --scale 100000000 --resume progress.json
```

The default `--goal all` protects the entire array. Use `--goal including` for the best possible protection of the new blocks. Both optimize a least singular value. They do not optimize expected error. The program emits the proposed unit direction as an integer vector `added` and bounds the optimum within two grid steps if it succeeds. Inspect `added` in the output JSON. Never treat a search checkpoint or local optimum as an upper certificate.

Use a fresh output name. Give `--budget 1000` with `--resume progress.json` to pause after 1,000 new tree nodes at a threshold. Rerun the same command with the same input and checkpoint to continue. Completed branches are reused and the final verifier checks the complete proof. The search may stall at a threshold, fail a rounding check or become too large. Try a smaller scale for lower precision. The theoretical size bound can grow exponentially in $d^2$.

### Reading the file

A `bw-completion-v1` file contains the original integer directions, the replacement, the goal, a positive integer `scale` and three score records.

* `old` covers square blocks of the fixed rows.
* `before` and `after` concern the blocks containing the original or proposed row, respectively.
* A record with `lo` equal to $r>0$ means $r/\mathrm{scale}<\text{score}\le(r+1)/\mathrm{scale}$. At $r=0$ the lower inequality is weak. The upper witness lists zero-based fixed-row indices.
* For the chosen goal, `upper/scale` bounds every possible replacement. With `all`, take the smaller of the lower bounds for `old` and `after`. With `including`, use the lower bound for `after`.
* A proof may give an unchanged block, an interlacing bound, or a binary tree. Number $(d-1)$-subsets in lexicographic order starting at zero. The root sign is positive. Traverse `nodes` in preorder. An integer splits on a subset, negative child first. A list of rows is a leaf. Each row holds a subset number and the coordinates of one test vector. The inequalities are in Section 4 of the paper.

## Eleven sensors in dimension six

Here the new sensor belongs to 252 square blocks. Another 210 stay fixed. With the ten evenly spaced harmonic rows, changing that sensor raises the score from below 0.000029 to above 0.020489. No direction can attain a score above 0.020491. Starting from the eleven-row optimized design in [m6.json](../certificates/frames/m6.json), no change to its first sensor alone can add as much as 0.000001.

The following checks are separate because the four searches have **57,183 terminal cases**. The first two commands use the standard library. The third regenerates the inputs with NumPy, calls both readers and prints the [integer intervals](large.csv). The last command also runs the optimizer and can take much longer.

```sh
python3 -B -O verify.py large/*.json.gz
python3 -B -O audit.py large/*.json.gz
python3 -B -O large.py
python3 -B -O large.py --repeat new-six-dimensional-proofs
```

[compact.py](compact.py) makes integer vectors shorter when the checks still pass. Run `python3 -B -O compact.py certificates/random4.json.gz shorter.json.gz` for a small example. An independent check can always begin with the compressed file. The readers require the full tree and its inequalities regardless of which program produced it.

## Repeat the experiments

```sh
python3 -B -O examples.py
python3 -B -O examples.py --repeat new-proofs
python3 -B -O noise.py simulation.csv --cache trial-blocks
python3 -B -O noise_audit.py simulation.csv
python3 -B -O noise_audit.py
python3 -B -O -m unittest discover -s .
```

[examples.csv](examples.csv) records integer endpoints and proof sizes. Search trajectories may differ across numerical environments. The reader checks the exact arrays stored in each file and the repeat mode compares the verified intervals.

[noise.csv](noise.csv) reports the mean squared error divided by $\sigma^2$, its standard error, the paired change from the original, the standard error of that change and the number of distances above 0.2. Each of the eight noise levels uses the same 65,536 draws. The signal is uniform on the unit sphere in $\mathbb R^4$. Independent Gaussian noise with standard deviation $\sigma/2$ is added to each amplitude, then negative observations are clipped to zero. Global amplitude least squares runs over all of $\mathbb R^4$. Error is Euclidean distance to the true signal or its negative, whichever is smaller.

[noise.py](noise.py) enumerates sign choices using residual projections. [noise_audit.py](noise_audit.py) independently regenerates the observations and maximizes projection energy using pair products. Both use the same random stream, so agreement is a check on the calculation. The simulation estimates do not prove a bound for other signals, instruments or decoders.
