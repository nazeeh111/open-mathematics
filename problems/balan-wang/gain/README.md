# Deterministic bounds and sensor design

A real sensor returns a magnitude. At the minimum count of $2m-1$ sensors, the worst square block gives the exact separation between signals up to sign. With the longest row of length one the [paper](../gain.pdf) proves

$$
 \tau_1(A)\le C m^{-3/2-2/43},\qquad
 \omega(A)\le C m^{-2-2/55},\qquad
 \tau_\infty(A)\le C m^{-5/2-2/79}.
$$

The scores use the sum of absolute errors, Euclidean error and largest absolute error, respectively. These upper bounds apply to every design. Their unspecified constants give no numerical threshold for an individual array. The exponential conjecture remains open.

## Choose weights for a given design

The [optimizer](equalize.py) reads a JSON object with a `rows` field of integer directions. Use at least $2m-1$ rows, $m\ge2$, with every $m$ independent. Enumerating the constraints costs exponential time at the critical count. Try the following commands in the problem directory or in `anc/` inside the source archive.

```sh
python3 -B -O gain/equalize.py orbits/unit/free-4.json weights-4.json
python3 -B -O gain/check_equalize.py --digits 12 weights-4.json
python3 -B -O gain/equalize.py orbits/unit/free-4.json finer.json --digits 15 --start weights-4.json
```

Multiply row $i$ of $A$ by the **square root** of its weight $v_i$. Put the resulting matrix into Parseval form by making its columns orthonormal. Write $D$ for the diagonal matrix of square roots.

$$
 Q_v=DA(A^\top D^2 A)^{-1/2}.
$$

The [14 records](weights/) enclose both the attained score $\tau_1(Q_v)$ and the best score over **all positive weights on those directions**. Each bracket is $[\mathrm{lo},\mathrm{hi}]/\mathrm{den}$, of width at most $10^{-12}$. For a common maximum row norm of one, divide the entire matrix by $R(Q_v)$, its largest row length. This extra factor varies with the weights. Optimality applies to the orthonormal-column normalization.

The exact iteration equalizes the worst scores at the sensor labels. The code tries rounded iterates and accelerates some steps by solving a linear system. Only the certificate determines validity. Rerunning the command checks existing data before reuse. With a small step limit a valid wider interval can be saved with a nonzero exit status. Continue from it with `--start` and a fresh output name. If the lower endpoint would round to zero, increase the precision or number of steps.

## Verify a certificate independently

For each choice of $m-1$ rows $J$, take a nonzero vector $z$ killed by those rows. For each $i$ outside $J$ compute

$$
 \frac{v_i(a_i z)^2}{\sum_j v_j(a_j z)^2}.
$$

Every fraction must be at least the square of the lower endpoint. At each sensor $i$, some $J$ must give a fraction no larger than the square of the upper endpoint. These witnesses bound every possible reweighting by Theorem 11.2. The [standalone verifier](check_equalize.py) finds the null directions by integer elimination, independently of the optimizer. The two methods checked 107,412 sensor and block pairs.

```sh
python3 -B -O gain/check_equalize.py --digits 12 --sources orbits/unit gain/weights/free-4.json
python3 -B -O gain/check_equalize.py --digits 12 --sources certificates/frames gain/weights/m8-refined.json
python3 -B -O gain/audit_scores.py
```

When names match, `--sources` checks exact equality of every row in the given order. For a different filename compare `rows` with the intended source as well. The [39 comparisons](weights.csv) cover 13 fixed arrays with three weight choices each. Every score or row length gives the lower endpoint of an interval one unit wide in units of $1/\mathrm{den}$. The first choice equalizes row lengths before whitening. The second uses the [Euclidean weights](../orbits/scale/) and the third optimizes the sum score. The integer rows define the examples, including the rounded Fourier and Paley inputs.

| Four dimensions at row cap one | Starting sum score | New sum score | Starting Euclidean score | New Euclidean score |
| --- | ---: | ---: | ---: | ---: |
| Random directions | 0.008626 | 0.033658 | 0.005267 | 0.016834 |
| Optimized directions | 0.244759 | 0.268351 | 0.161282 | 0.152636 |
| Fourier directions | 0.240350 | 0.240350 | 0.148053 | 0.148053 |

[Figure 6](../gain.pdf#page=26) shows the trade-off. Values above are rounded to six decimals. The [first calculation](compare_weights.py) checks positive definiteness of shifted Gram matrices. The [second calculation](audit_scores.py) uses determinants of exchanged blocks and a different elimination. It checks the input labels, all 24,843 block tests, upper witnesses and both row normalizations.

## Reconstruct a signal

The [rational decoder](sum_decode.py) uses literal integer rows. With no readings it runs constructed examples including a pair differing in just one magnitude. Their output midpoint forces the sharp small-noise error for both signals. The program also tests a trimmed fit with outliers and an additional error. The flag `--integer-design` replaces the square-root multipliers by scaled integers and checks the original certificate again with their exact squares. A failure stops the calculation.

```sh
python3 -B -O gain/sum_decode.py gain/weights/free-4.json --integer-design
python3 -B -O gain/sum_decode.py gain/weights/free-4.json --readings 2 3 -1/3 4 5 6 7 --trim 1 --budget 0
```

Given readings, the default decoder first finds a best fit in the sum norm. It uses the inferred signs to invert the $m$ largest readings as in Proposition 11.1. For $k>0$, `--trim k` minimizes the sum of the $2m-1-k$ smallest residuals and returns that minimizer. This handles arbitrary outliers on almost every signal in the absence of background noise when $2m-1-2k\ge m+1$. Exceptional signals can have an ambiguity even for one changed reading.

With `--budget` specify a bound on the sum of the remaining absolute errors. A nonempty certificate bounds **squared** distance up to sign under that assumption, by Proposition 11.3. A null result means this sufficient test is inconclusive. The returned coordinates are the coefficients $z$ for the actual integer matrix $U$, with predicted data $|Uz|$. The Parseval convention measures a signal by $\|Uz\|_2$. Use `--raw-metric` to measure $\|z\|_2$ instead. The program applies no row cap to the input data.

## Noise experiment

The [simulation](noise.py) and [independent replay](audit_noise.py) require NumPy. Versions are pinned in [requirements.txt](../requirements.txt). The other scripts need only the Python standard library. Reproduce [Table 4](../gain.pdf#page=28) and the other 102 decoder comparisons with

```sh
python3 -B -O gain/noise.py > replayed-noise.csv
python3 -B -O gain/audit_noise.py replayed-noise.csv
python3 -B -O gain/audit_noise.py gain/noise.csv
```

We paired 8,192 unit signals and noise draws across three fixed arrays, three choices of weights, three decoders and four error settings. An impulse adds the stated positive amount at one uniform random index. Background errors are independent Gaussian coordinates before scaling to the indicated sum of absolute errors. Negative observations are clipped to zero. In the [CSV](noise.csv), `mse` averages squared distances up to sign. The `median` and `p95` entries are square roots of interpolated quantiles of those squared distances. The `change` column subtracts the starting mean squared error for the same directions and decoder. The `paired_se` column reports the sample standard deviation of paired differences divided by the square root of the number of signals. The results describe a simulation with seed 122912. They do not predict performance on hardware.

In the optimized directions with starting weights, trimming one residual reduced the median error from 0.161983 for least squares to 0.000743 when an impulse of 0.25 was added to a background budget of 0.002. Without that impulse least squares had the smaller median. See the paper for the separate deterministic guarantees.

## Reproduce the checks

Use Python 3.11 or later with its standard library. Start in the problem directory or in `anc/` inside the extracted source archive.

```sh
python3 -B -O gain/check_powers.py
python3 -B -O gain/check_tables.py
python3 -B -O gain/check_moments.py certificates/frames/m4.json certificates/frames/m5-refined.json certificates/frames/m6.json
python3 -B -O gain/check_tail.py certificates/frames/m4.json certificates/frames/m5-refined.json certificates/frames/m6.json
python3 -B -O gain/audit_tail.py --unique gain/tail.jsonl certificates/frames/m4.json certificates/frames/m5-refined.json certificates/frames/m6.json
python3 -B -O gain/check_extrapolation.py certificates/frames/m4.json certificates/frames/m5-refined.json certificates/frames/m6.json
python3 -B -O gain/check_frames.py certificates/frames/m4.json certificates/frames/m5-refined.json certificates/frames/m6.json
python3 -B -O -m unittest discover -s gain
```

## Read the numerical example

Pick four of the seven sensors in the [first example](../certificates/frames/m4.json). Divide each row by its Euclidean length. The four singular values $s_1\le s_2\le s_3\le s_4$ measure how much the block stretches signals in four perpendicular directions. The smallest $s_1$ among all 35 blocks is the array score $\omega$.

The other directions tell us something different. Proposition 10.3 bounds their combined contribution
$\Phi_\omega=\sum_{j=2}^m\omega^2/(s_j^2-\omega^2)$.
It is larger when several directions are weak together. The two circled points in Figure 5 are shown below, rounded to six decimals. Labels start at zero.

| Rows | $s_1$ | $s_2$ | $s_3$ | $s_4$ | $\Phi_\omega$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1, 3, 5, 6 | 0.184525 | 0.882481 | 1.211393 | 1.311376 | 0.089674 |
| 2, 3, 4, 6 | 0.379193 | 0.546701 | 1.215165 | 1.442465 | 0.168809 |

[blocks.py](blocks.py) recreates the [35 rows of plot data](spectra.csv). The last two columns give plotting coordinates in centimeters. The program checks the coordinates against the LaTeX markers and refuses ambiguous rounding. In the repository run

```sh
python3 -B -O gain/blocks.py certificates/frames/m4.json --check-plot gain.tex
```

Inside `anc/` change the last argument to `../gain.tex`. Omit `--check-plot` and its argument for your own critical design in the same integer direction format. Increase `--bits` if a comparison cannot be resolved. The enumeration grows exponentially.

### Two checks of the spectral sum

[check_tail.py](check_tail.py) verifies the supplied strict lower score bound $L$ on all blocks and the upper bound $H$ on its witness. It evaluates $Q=L^2\operatorname{tr}((G-L^2I)^{-1})$ by cofactors for the normalized row Gram matrix $G$. To test $\Phi_L>h$ it checks $Q>h$ and positive definiteness at the shifted threshold $L^2+L^2/(Q-h)$. The inequality in Section 10.2 bounds the change from $L$ to $\omega$.

In [tail.jsonl](tail.jsonl), divide `lo` and `hi` by `den` to obtain a strict lower bound and an inclusive upper bound on the maximum over all blocks. The listed rows witness the lower bound. The separate [audit_tail.py](audit_tail.py) expands the characteristic polynomial and counts its roots below rational cuts by Descartes’ rule. All roots are real. The `--unique` option proves that each supplied witness is the only maximizer by comparing disjoint intervals.

| Dimension | Blocks | Maximum $\Phi_\omega$ | Unique maximizing rows |
| ---: | ---: | ---: | --- |
| 4 | 35 | $(0.168809,0.168810]$ | 2, 3, 4, 6 |
| 5 | 126 | $(0.126450,0.126451]$ | 1, 2, 3, 4, 7 |
| 6 | 462 | $(0.087992,0.087993]$ | 0, 1, 4, 5, 8, 9 |

The `strict_cap` field reports whether the computed intervals prove strict inequality in Proposition 10.3 with a unit added row. Equality is possible in other examples.

## Exponents in the slab proof

[check_powers.py](check_powers.py) represents $K^a\xi^b$ by the pair $(a,b)$ of rational exponents. Here $\xi$ grows faster than every fixed power of $\log m$ and slower than every positive power of $K$. A ratio with $a<0$, or with $a=0$ and $b<0$, goes to zero even after multiplication by fixed logarithmic powers.

[Table 2 and Figure 4](../gain.pdf#page=18) compare several widths. A common challenge is to find a scale at which rows that were nearly invisible begin to respond. A higher moment helps at a narrow width. A lower moment reduces the cost of a wide interval. The proof uses the same sample for all the comparisons.

| Error norm | Example orders | Limiting denominator | Explicit gain |
| --- | --- | ---: | ---: |
| Sum | 10, 6, 2 | $85/4$ | $2/43$ |
| Euclidean | 14, 8, 2 | $464/17$ | $2/55$ |
| Maximum | 22, 14, 4, 2 | $118/3$ | $2/79$ |

Any fixed gain strictly **below** the reciprocal of the limiting denominator works for that norm. Equality is not asserted. For all $1\le q\le\infty$ put $x=1-1/q$. The paper gives gain $1/\max(43/2+12x,31/2+24x)$ beyond the power $3/2+x$. The seven intervals of Table 2 check this with a uniform positive margin. The small positive power of the completion volumes is $1/4096$ in this estimate. The primary calculation works backwards over decreasing lists of even moment orders. An [enumeration test](test_choices.py) checks the optimum at six values of $x$ by enumerating all lists that can meet the target cost after two necessary lower bounds.

Use `python3 -B -O gain/check_powers.py --x 2/3` to evaluate another rational position, here $q=3$. The [table reader](check_tables.py) compares the interval endpoints and margins, both width calculations in Figure 4, the normalized sensor coordinates of Figure 6 and the noise table with the LaTeX. The [tests](test_gain.py) also check that an inadequate slack exponent or a changed plot coordinate fails.

## The sum over angles

The key identity in [Lemma 5.1](../gain.pdf#page=7) exchanges the order of two sums so the determinant weight and the large coefficient concern the same set of labels. Run [check_moments.py](check_moments.py) on integer rows with at least two columns and two extra rows. In this calculation each row is used with its given length. The checker makes no assumption about a row budget.

The program recomputes absolute minors by two methods. For every plane it checks the reversible sum using the reciprocal of the largest entry in each kernel column in place of an angular gap. This choice tests the identity and power inequality without a trigonometric approximation. The geometric comparison with angular distances is a written proof. Every term tested is rational after taking powers and cancelling common factors, including for the root-mean-square choice. The program also checks the first-moment ratio estimate on every block using the explicit coefficient 16.

## Lean verification

Run from the [pinned Lean directory](../lean/README.md) with the dependency cache available.

```sh
lake build
lake env lean ../gain/Angular.lean
lake env lean ../gain/MixedWidths.lean
lake env lean ../gain/Weights.lean
```

[Angular.lean](Angular.lean) covers the two power means, the reversal of the symmetric sum, its normalization, and the next moment assuming the indicated changes of measure and coefficient bound. It also checks how the thresholds behave when the direction moves, and the arithmetic that gives a discrepancy at the first successful comparison. [MixedWidths.lean](MixedWidths.lean) includes the weighted Cauchy–Schwarz step, the scalar spectral comparison and auxiliary inequalities from the earlier two-width argument. These files cover parts of the argument. The integral estimates, measure changes and final asymptotic bounds are written proofs.

[Weights.lean](Weights.lean) proves the upper certificate from a witness at each label, together with scalar comparisons for the proof, including the bound by endpoint interpolation. The full uniform instability bound is a written proof.

## Extrapolation from bounded data

[check_extrapolation.py](check_extrapolation.py) takes the literal `rows` from an integer matrix with at least two columns and at least two more rows than columns. It makes **no row normalization**. The quantity computed is

$$
 \mathcal R(A)=\max_{|B|=d}\max_{\|v\|_\infty\le1}\|A_{B^c}A_B^{-1}v\|_1,
$$

where $d$ counts columns. Its value is reported as a numerator and a positive denominator. The maximizing block uses zero-based labels. A zero maximal minor causes rejection. Runtime is exponential.

The first method computes signed determinants by expansion in the last column. For blocks with a sign factorization it takes the sum of all absolute entries of the extrapolation matrix. The second uses fraction-free elimination for cofactors, then evaluates every sign input up to simultaneous reversal on **all** blocks. It checks exact agreement of the maxima. A further check uses the sums of absolute minors over all one-label extensions in both frames. It verifies the four-evaluation identity on every block, exterior label and unordered pair of interior labels. The constants converting these sums to means cancel.

For Euclidean input and a sum of absolute outputs, the program separately enumerates signs on the omitted labels and reports the square of the unscaled operator norm. In the sum-input case it checks the maximum at each possible input label. The output fields omit the factor $d^{1/q}$ in the definition of $\mathcal L_q$.

| Input dimension | All blocks | Admissible blocks | Sign inputs up to reversal | $\mathcal R$ rounded |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 35 | 11 | 280 | 25.486436 |
| 5 | 126 | 25 | 2,016 | 64.464650 |
| 6 | 462 | 72 | 14,784 | 117.304501 |

The rows in the three inputs have nearly equal integer lengths. Replacing each direction by a unit row defines another array. These exact rational values are for the input as stored.

## Complementary frames

[check_frames.py](check_frames.py) reads only `rows` from each input, an array of nonzero integer directions of size $(2m-1)\times m$ with $m\ge3$. It normalizes each row to unit length and then whitens the columns. All reported quantities concern the resulting Parseval matrix $Q$. This second transformation changes the singular values and the maximum row length. A zero maximal determinant causes rejection.

The first implementation of the squared minors expands maximal determinants by columns and sums over extensions. A separate calculation uses the row Gram matrices $P=QQ^\top$ and $I-P$ and fraction-free elimination. In the latter calculation row lengths are cleared on both sides of the Gram matrices before elimination. Each complementary maximal minor is compared to its counterpart. For every square basis, each exterior label and each unordered pair of interior labels, the program checks the corresponding squared Euclidean distance identity with Gram volumes in place of the mean absolute determinants by cross multiplication. All squared distances use ratios of Gram minors. The factors $m$ and $m-1$ from the two frame scalings cancel.

The `exchange` field gives a maximizing basis, a label to remove and a label to add. All indices start at zero. Divide the endpoints of `kappa` and `parseval_score` by `den`, with inclusive endpoints. The first interval encloses the largest absolute ratio of adjacent maximal minors. For the second we use
$$
 (1+m(m-1)\kappa^2)^{-1/2}
    \le\omega(Q)\le(1+\kappa^2)^{-1/2}.
$$
The upper bound uses a single entry attaining $\kappa$. The lower bound uses the Frobenius norm. These bounds can be much wider than the [direct singular-value brackets](../crowding/). This check is useful for distinguishing the exchange ratio, which is invariant under a common invertible right transformation of a fixed array, without any further row normalization, from a score that uses a specific metric. Calling the program again on transformed input directions also normalizes each row again. This can change both quantities.

| Input | Bases | Label triples | $\kappa$ rounded |
| --- | ---: | ---: | ---: |
| [4](../certificates/frames/m4.json) | 35 | 630 | 3.202694 |
| [5](../certificates/frames/m5-refined.json) | 126 | 5,040 | 7.154606 |
| [6](../certificates/frames/m6.json) | 462 | 34,650 | 8.257715 |

These examples test exact identities in small dimensions. They do not give an upper bound on the best designs as the dimension grows.
