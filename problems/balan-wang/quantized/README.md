# What can rounded magnitudes hide?

These programs accompany *Quantized real phase retrieval at the minimum measurement count*. The design search takes integer directions, dividing each by its own length. The small exact decoder and finite equality test take a rational matrix with one common denominator. The finite equality tests also allow a specified signal metric. All integer proofs use Python 3.11 or newer and the standard library. The numerical optimizer, simulation and full test run need [NumPy and SciPy](../requirements.txt).

Run commands from the directory that contains `quantized/`, or from `anc/` inside the extracted article.

## What the quantities mean

A signal is in the Euclidean unit ball. Each reading is its absolute inner product with a row of length at most one. The designs in the comparison table use unit rows. Codes use the nearest of $L+1$ equally spaced amplitude levels from 0 to 1, including both endpoints. A half-step tie goes up. For $b$ bits put $L=2^b-1$. Signal distance is the smaller Euclidean distance after allowing either overall sign.

| Quantity | Interpretation |
| --- | --- |
| $D_L$ | Supremum distance between signals with the same codes. |
| $D_L^1$ | The same supremum with the additional requirement that all but at most one magnitude agree **before** rounding. |
| $h$ | Smallest distance of a row from a hyperplane spanned by $m-1$ other rows. |
| $L_0$ | First interval count such that $D_L^1=1/(Lh)$ at every $L\ge L_0$. |
| $H$ | Limit of $L D_L$, also an upper bound on $L D_L$ for every grid. It is the largest norm of an inverse square block acting on a sign vector. |

The [comparison table](results.csv) contains certified intervals for $1/h$, $H$ and $D_L^1$ at three grids. It covers thirteen specific arrays, including rounded Fourier and Paley directions, random directions and designs obtained by numerical optimization. The program does not compute $D_L$ exactly on every finite grid. A lower endpoint for $D_L^1$ is also a lower bound for $D_L$.

## Verify the designs

~~~sh
mkdir -p .runs
python3 -B -O quantized/cell.py orbits/unit/random-4.json .runs/grid.json --intervals 15 255 4095
python3 -B -O quantized/box.py orbits/unit/random-4.json .runs/limit.json
python3 -B -O quantized/audit.py orbits/unit/random-4.json .runs/grid.json
python3 -B -O quantized/audit.py orbits/unit/random-4.json .runs/limit.json
python3 -B -O quantized/compare.py
python3 -B -O figures/rounding.py
~~~

[compare.py](compare.py) checks the finite bounds for the original and [fitted](fitted.json) seven-sensor designs, the two thirteen-sensor examples and the sharp threshold for one split on 47 sensors. [The 22-bit example](../rounding.md) uses the latter directions. It also has a [live reader](https://nazeeh111.github.io/research/balan-wang/#two-blocks).

The programs read only the `rows` list of integer directions in each design. Use $2m-1$ nonzero rows of length $m\ge2$. Every $m$-row block must be nonsingular. Programs check this and use zero-based labels. They enumerate all the splits or signs and are intended for small dimensions.

* [cell.py](cell.py) uses integer elimination for the two normals of each split. It checks the cell and norm inequalities at rational test distances. The stored witness gives the exceptional label `i`, the row labels `v` for the normal with larger absolute projection there, and a common code at the lower test distance. The other normal uses all remaining labels except `i`. The displayed interval is in units of $10^{-d}$ for `digits` equal to $d$. Both endpoints safely bracket the supremum, including open boundaries.
* [box.py](box.py) walks through all sign choices up to sign reversal, using updated vectors and an explicit error bound for replacing square roots by dyadic numbers. Its output stores a maximizing candidate as a lower certificate. All upper comparisons cover every block and every sign.
* [audit.py](audit.py) performs separate calculations with exterior products, tests every split for the upper endpoint and evaluates quadratic forms for the sign search. It checks the two certificate formats separately or together. No solver state is needed. In the box file, `bits` specifies internal precision, independently of the number of bits per sensor.

## Rebuild the table or propose a new design

~~~sh
python3 -B -O -m unittest discover -s quantized
python3 -B -O quantized/bench.py --check
python3 -B -O quantized/audit.py
python3 -B -O quantized/check_paper.py
python3 -B -O quantized/bench.py --work .runs/table > .runs/grid.csv
cmp .runs/grid.csv quantized/results.csv
python3 -B -O quantized/improve.py orbits/unit/random-4.json .runs/new.json --steps 80 --work .runs/fit
python3 -B -O quantized/box.py .runs/new.json .runs/new-limit.json
python3 -B -O quantized/audit.py .runs/new.json .runs/new-limit.json
python3 -B -O quantized/compare.py --make .runs/fitted-result.json
cmp .runs/fitted-result.json quantized/fitted-result.json
~~~

The table replay resumes between arrays, checking completed records. The optimizer resumes between numerical steps. Use a new search directory to reproduce the sequence of steps. The optimizer minimizes $H$ by linearizing the most restrictive inverse norms and checking each proposal over all blocks and signs. Different library versions and processors can choose different directions. The published result is the saved integer array. Its guarantees use that array directly. No optimality over all designs is claimed.

## Recover a signal with a guaranteed error

~~~sh
python3 -B -O quantized/decode.py quantized/sample.json .runs/ball.json
python3 -B -O quantized/enclosure.py quantized/sample.json .runs/ball.json
~~~

For this decoder give integer `rows`, a common positive integer `divisor` and a list of `codes` between zero and `L` inclusive. Each physical row equals its stored row divided by the divisor and has norm at most one. The optional `error` is a nonnegative rational pair giving the maximum absolute additive amplitude error per sensor **before** clipping to $[0,1]$ and rounding. The data are assumed to come from a signal in the unit ball.

[decode.py](decode.py) bounds a closed enlargement of the possible measurements, dropping the signal norm constraint after using the row cap. It returns an estimate, an exact squared radius, a comparison bound based on the data interval width, and contact points with weights. [enclosure.py](enclosure.py) checks every signed cell independently. This slower replay is useful in small examples. An empty relaxed cell causes rejection. A nonempty relaxation does not guarantee a physical input existed. For the [sample](sample.json) the output is $(2/5,-4/15)$ and the squared radius is $169/45000$. Optimality is for the Euclidean ball after the stated orientation and relaxation. The decoder has no general claim of minimax optimality for the original cell.

## Test exact equality on a particular grid

For a full cell the upper bound on the distance is $H/L$. The following commands test whether this bound is the exact supremum. The procedure can be expensive even in low dimension because it enumerates integer centers. The sample files are deliberately small.

~~~sh
python3 -B -O quantized/first.py quantized/boundary.json .runs/first.json
python3 -B -O quantized/first.py quantized/resonant.json .runs/prefix.json --through 8
python3 -B -O quantized/saturate.py quantized/boundary.json .runs/closed.json --intervals 4
python3 -B -O quantized/saturation_audit.py quantized/boundary.json .runs/closed.json
python3 -B -O quantized/saturate.py quantized/resonant.json .runs/equal.json --intervals 9
python3 -B -O quantized/saturation_audit.py quantized/resonant.json .runs/equal.json
python3 -B -O quantized/check_paper.py
~~~

Use an integer matrix "rows" and a positive integer "divisor". They give a rational matrix $M$ by common division. An optional integer symmetric "metric" divided by "metric_divisor" gives the positive definite matrix $G$ for the squared signal norm $y^\top G y$. The default metric is the identity. If $G=R^\top R$, the physical Euclidean signal is $Ry$ and the sensor rows are $MR^{-1}$. All physical row lengths must be at most one. This test is for noiseless rounding.

The [first example](boundary.json) has a closed candidate at four intervals, yet the tie rule makes it impossible to approach. It first reaches equality at ten intervals. The [second example](resonant.json) first reaches equality at nine intervals. In the output the integer center and both inward directions use the coordinates of the maximizing block. [The independent verifier](saturation_audit.py) expands determinants and uses Fourier–Motzkin elimination to check the signed linear constraints for every closed candidate. It checks both positive and negative results.

[first.py](first.py) uses a third method. At a maximizing block it checks the remaining amplitudes with ties reversed at the limiting endpoints, and scans one integer coordinate with bounded intervals for the others. Rational rows admit a finite search bound from an integer kernel vector. The cost may be high if denominators are large. Use the optional "through" limit for an exact prefix search. These calculations concern equality of a supremum. A pair can approach the bound without attaining it.

## Compare numerical errors and proof scope

~~~sh
python3 -B -O quantized/trial.py
python3 -B -O quantized/trial_check.py
~~~

[trial.py](trial.py) uses 16,384 synthetic unit-ball signals shared between the designs. The errors are either zero or independent uniform values between minus and plus half a step, with a shared draw for the two designs. Clipping and rounding follow. The output minimizes the unconstrained global amplitude least-squares residual by checking every sign pattern up to overall reversal. RMSE is the square root of mean squared signal error up to sign. The difference column subtracts the original squared error from the fitted one. The standard error uses paired observations. [trial_check.py](trial_check.py) uses a separate singular-value decomposition and compares all estimates and [six summaries](noise.csv). This simulation is separate from the deterministic guarantees and uses no hardware measurements.

[Rounding.lean](Rounding.lean) checks the maximum-coordinate stability relation, the basic rounding obstruction and finite comparisons. [Jung.lean](Jung.lean) proves the sharp radius theorem for Euclidean space modulo sign, including the general upper bound and a planar example. From [lean](../lean/), run `lake build`, `lake env lean ../quantized/Rounding.lean` and `lake env lean ../quantized/Jung.lean`. The asymptotic arithmetic argument and Python computations remain outside the formal proof.
