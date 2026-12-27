# Finite checks for the power bound

The [proof](../gain.pdf) gives $\omega\le C m^{-2-1/100000}$ for real critical arrays with maximum row length at most one. The programs check two parts of the calculation. They require Python 3.11 or later, with no third-party packages. From the problem directory or `anc/` of the extracted archive run

```sh
python3 -B -O gain/check_powers.py
python3 -B -O gain/check_frames.py certificates/frames/m4.json certificates/frames/m5-refined.json certificates/frames/m6.json
python3 -B -O -m unittest discover -s gain
```

## Powers in the slab argument

[check_powers.py](check_powers.py) uses rational numbers for exponents. With $m=K^{90000}$, it checks the powers needed to discard nearly dependent tuples, bound the number of close pairs from below and compare two bounds for the probability of the union of patches. The lower probability has order at least $K^{-737}$ and the upper bound has order at most $K^{-758}$, leaving a gap of 21 in the exponents. At the marked sites the predicted hole has scale $K^{307}$, above the test scale $K^{300}$.

The verifier takes the inequalities of the paper as inputs. It neither proves the geometric steps nor produces a finite dimension at which the asymptotic contradiction starts.

## Complementary frames

[check_frames.py](check_frames.py) reads only `rows` from each input, an array of nonzero integer directions of size $(2m-1)\times m$ with $m\ge3$. It normalizes each row to unit length and then whitens the columns. All reported quantities concern the resulting Parseval matrix $Q$. This second transformation changes the singular values and the maximum row length. A zero maximal determinant causes rejection.

The first implementation of the squared minors expands maximal determinants by columns and sums over extensions. A separate calculation uses the row Gram matrices $P=QQ^\top$ and $I-P$ and fraction-free elimination. In the latter calculation row lengths are cleared on both sides of the Gram matrices before elimination. Each complementary maximal minor is compared to its counterpart. For every square basis, each exterior label and each unordered pair of interior labels, the program checks the squared distance identity of the paper by cross multiplication. All squared distances use ratios of Gram minors. The factors $m$ and $m-1$ from the two frame scalings cancel.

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
