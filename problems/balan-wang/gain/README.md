# Exact checks for the power bound

For real critical arrays with maximum row length one, the [proof](../gain.pdf) gives $\omega\le C m^{-2-1/32000}$ and $\tau_\infty\le C m^{-5/2-1/32000}$. Here $\tau_\infty$ measures errors by the largest absolute coordinate. The programs check parts of the calculation. They require Python 3.11 or later, with no third-party packages. From the problem directory or `anc/` of the extracted archive run

```sh
python3 -B -O gain/check_powers.py
python3 -B -O gain/check_extrapolation.py certificates/frames/m4.json certificates/frames/m5-refined.json certificates/frames/m6.json
python3 -B -O gain/check_frames.py certificates/frames/m4.json certificates/frames/m5-refined.json certificates/frames/m6.json
python3 -B -O -m unittest discover -s gain
```

## Powers in the slab argument

[check_powers.py](check_powers.py) uses rational arithmetic. With $m=K^{31000}$ it checks the powers used to discard nearly dependent tuples, count close pairs and compare two bounds on the measure of a union of patches in dimension fourteen. After the common factor $P=S_1/S_{14}$ is removed, the lower estimate has order at least $K^{-1366}$ and the upper estimate at most $K^{-1371}$. The marked rows have offsets of order at least $K^{291}$, above the test scale $K^{290}$.

The verifier takes the geometric inequalities as inputs. It does not give a finite dimension at which the asymptotic contradiction starts.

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
