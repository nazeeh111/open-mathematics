# Checking the deterministic bound

For $2m-1$ real unit sensors, the [paper](../gain.pdf) proves

$$
 \omega(A)\le C m^{-2-1/29},\qquad
 \tau_\infty(A)\le C m^{-5/2-1/72}.
$$

The first bound measures changes in the Euclidean norm of the readings. The second measures the largest individual change. Allowing fixed powers of $\log(2m)$ improves the two exponents to $2+17/481$ and $5/2+9/640$. The exponential conjecture remains open.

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

| Noise norm | Moment orders | Power $N$ in $m=(K\xi)^N$ |
| --- | --- | ---: |
| Maximum | 20, 18, 14, 2 | $640/9$ |
| Euclidean | 14, 8, 2 | $481/17$ |

The program works backwards from the last interval. It compares stopping at each step with switching to every smaller even order. A separate [enumeration test](test_choices.py) checks the optimum by generating every decreasing sequence starting with an even order up to 20. These numbers are sharp for the stated power comparisons. The optimal frame asymptotics remain open.

The [table reader](check_tables.py) checks the entries of Tables 1 and 2 and the four rounded powers in Figure 4 against the actual LaTeX. The [regression tests](test_gain.py) include a choice with a leading exponent of zero and a second exponent of $97/17$. That choice fails. With the power 7 used in the proof the second exponent is $-56/17$.

## The sum over angles

The key identity in [Lemma 5.1](../gain.pdf#page=7) exchanges the order of two sums so the determinant weight and the large coefficient concern the same set of labels. Run [check_moments.py](check_moments.py) on integer rows with at least two columns and two extra rows. In this calculation each row is used with its given length. The checker makes no assumption about a row budget.

The program recomputes absolute minors by two methods. For every plane it checks the reversible sum using the reciprocal of the largest entry in each kernel column in place of an angular gap. This choice tests the identity and power inequality without a trigonometric approximation. The geometric comparison with angular distances is a written proof. Every term tested is rational after taking powers and cancelling common factors, including for the root-mean-square choice. The program also checks the first-moment ratio estimate on every block using the explicit coefficient 16.

## Lean verification

Run from the [pinned Lean directory](../lean/README.md) with the dependency cache available.

```sh
lake build
lake env lean ../gain/Angular.lean
lake env lean ../gain/MixedWidths.lean
```

[Angular.lean](Angular.lean) covers the two power means, the reversal of the symmetric sum, its normalization, and the next moment assuming the indicated changes of measure and coefficient bound. It also checks how the thresholds behave when the direction moves, and the arithmetic that gives a discrepancy at the first successful comparison. [MixedWidths.lean](MixedWidths.lean) includes the weighted Cauchy–Schwarz step, the scalar spectral comparison and auxiliary inequalities from the earlier two-width argument. These files cover parts of the argument. The integral estimates, measure changes and final asymptotic bounds are written proofs.

## Extrapolation from bounded data

[check_extrapolation.py](check_extrapolation.py) takes the literal `rows` from an integer matrix with at least two columns and at least two more rows than columns. It makes **no row normalization**. The quantity computed is

$$
 \mathcal R(A)=\max_{|B|=d}\max_{\|v\|_\infty\le1}\|A_{B^c}A_B^{-1}v\|_1,
$$

where $d$ counts columns. Its value is reported as a numerator and a positive denominator. The maximizing block uses zero-based labels. A zero maximal minor causes rejection. Runtime is exponential.

The first method computes signed determinants by expansion in the last column. For blocks with a sign factorization it takes the sum of all absolute entries of the extrapolation matrix. The second uses fraction-free elimination for cofactors, then evaluates every sign input up to simultaneous reversal on **all** blocks. It checks exact agreement of the maxima. A further check uses the sums of absolute minors over all one-label extensions in both frames. It verifies the four-evaluation identity on every block, exterior label and unordered pair of interior labels. The constants converting these sums to means cancel.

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
