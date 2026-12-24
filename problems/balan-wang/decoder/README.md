# Exact recovery from rationally encoded amplitudes

The implementation follows *Sharp error bounds for recovery up to sign with unknown noise* in `recovery.tex`. It is designed for small, fully specified examples at the critical real measurement count. Only the Python 3.11 or newer standard library is required for recovery and verification. The example generator also uses NumPy.

## Use

Run in the problem directory or in the ancillary directory of the source archive.

```sh
python3 -B -O decoder/compare.py certificates/recovery/pair-*.json
python3 -B -O decoder/recover.py certificates/recovery/pair-4.json .runs/replayed.json
python3 -B -O decoder/verify.py .runs/replayed.json
python3 -B -O -m unittest discover -s decoder
```

For a new observation put the following object in a JSON file and pass that file and a new output path to `recover.py`. The output is saved only after verification. Calling the same command again recomputes the result and compares it to the saved record.

```json
{
  "format": "bw-observation-v1",
  "rows": [[1, 0], [1, 2], [1, -2]],
  "lower_squared": "2/5",
  "data": [1, 20, 20]
}
```

Each row $X_i$ must contain $m$ integers and be nonzero. There are $n=2m-1$ rows. It represents the unit sensor $A_i=X_i/\sqrt{q_i}$ with $q_i=\sum_j X_{ij}^2$. The supplied rational number $b_i$ in `data` represents the amplitude $b_i/\sqrt{q_i}$ in the unit-row convention. Thus the last two values in the example encode $20/\sqrt5$ each. Negative observations are clipped to zero. Rational scalars are integers or strings, such as `"1/4"`. `lower_squared` is a positive number $a=w^2\le\omega(A)^2$ for the normalized directions. It is checked, including the case of equality. A record in the `bw-direction-v1` format gives $a=(\mathrm{lo}/\mathrm{den})^2$. The implicit tight-frame records require a different realization and cannot be used by copying their rows.

The record contains both the estimate of the common center decoder and a globally minimizing amplitude least-squares estimate. Signal vectors are rational in ordinary Euclidean coordinates. Either overall sign represents the same answer. The three-row example gives the orbit of $(0,10)$ for the center. Its least-squares fit is the orbit of $(5/7,10)$.

## Scope of the certificate

For $m$ even use $c_m=1/\sqrt3$. For $m$ odd use $c_m=\sqrt{2/5}$. For a true signal $x$ and additive error $e$ in the unit-row amplitudes, the estimate satisfies

$$
d(\widehat x,x)\le\|e\|_2/w\quad\text{if}\quad
\|e\|_2<c_m w\|x\|_2,\qquad
d(z,x)=\min(\|z-x\|_2,\|z+x\|_2).
$$

No noise level or true signal enters the solver. The certificate does not determine whether a real instrument or a particular unknown signal satisfies the hypothesis. A known signal lower bound and noise upper bound can establish it. The condition is strict. If no sign class qualifies, the center output is zero. The least-squares output still solves the clipped least-squares problem. The center and least-squares objectives differ.

Bit $i$ of a sign mask is one for a minus sign on row $i$, with indices starting at zero. Before orientation the last bit is zero. After orientation every retained mask agrees in a majority of positions with `anchor`. `weights` lists pairs of oriented masks and probabilities. `bound` is the maximum quadratic excess from the paper, which must be nonpositive. A zero excess is allowed. For the empty list there is no anchor or excess. `retained` counts classes up to reversal. A clean check independently verifies all of the following.

* It enumerates square row sets and tests the shifted Gram matrices by fraction-free elimination. Every proper leading pivot is positive, and the last may be zero.
* It calculates the retained classes by direct enumeration of sign cuts with integer weights, using rational triangular solves. This differs from the Gray traversal in the solver.
* For every retained class it checks the signed quadratic inequality at the exact maximizing signal. The supplied active weights verify optimality of the common center. The pointwise error guarantee needs only the inequalities.
* It verifies the least-squares estimate by comparison with every sign class, checking the amplitude residual as well.

The verification code imports no solver code. Verification repeats the combinatorial work and can take time. There are $\binom{2m-1}m$ row tests and $2^{2m-2}$ sign classes. The number of rational arithmetic operations and integer sizes are separate costs. Avoid untrusted or resource-exhausting inputs. To repeat the calculations run `verify.py` directly on one or more result files.

## Deliberate midpoint examples

The example files include an optional `pair` field inside the observation, ignored by the solver. `compare.py` checks the hypotheses on both true inputs as well as the decoder certificate and prints the floor of $10^6$ times the larger normalized error for each estimator. A ratio close to two is a worst-case effect, with no implication for median errors. An exact example generator uses rounded numerical vectors and exact cofactors for the four larger pairs.

```sh
python3 -B decoder/make_pair.py certificates/frames/m4.json certificates/frames/m7.json certificates/frames/m9.json certificates/frames/m10.json --dir .runs/pairs
python3 -B -O decoder/compare.py .runs/pairs/pair-*.json
```

The inputs include all measurement directions and all observations. The integer arrays and rational solutions are sufficient for replay without a numerical SVD. Different numerical libraries may choose the opposite sign for a starting vector.

## Worst amplification of clipped least squares

Given integer directions at the critical count, compute an interval for the exact supremum $K$ of reconstruction error divided by noise norm, allowing all true signals and all nonzero noise. This uses the spectral theorem in the paper. The same supremum holds under any strictly positive relative noise cap. It is independent of the tie rule for the global minimizer.

```sh
python3 -B -O decoder/amplify.py certificates/frames/m4.json --output .runs/amplification
python3 -B -O decoder/check_amplify.py --direct .runs/amplification/m4.json
python3 -B -O decoder/check_amplify.py --sanitize certificates/amplification/*.json
```

The generator and direct verifier need only the Python standard library. The last command uses a C++17 compiler with signed 128-bit integers for the upper tests. Omit `--sanitize` where that option is unavailable. The fast checker supports at most 40 rows and stops if more than 10,000 blocks need exact retries. If the fast check is inconclusive, use `--direct` for an exhaustive rational calculation. Its running time can be substantial. A `bw-amplification-v1` certificate contains all directions and does not require the original score certificate. Its interval is $[\mathrm{lo}/\mathrm{den},\mathrm{hi}/\mathrm{den})$, with a lower witness and a strict upper test on every square block. This convention is reversed from the bounds on the smallest singular value. Every index starts at zero.

To compute $K$ for another frame, supply `{"format":"bw-direction-v1","rows":[[1,0],[1,2],[1,-2]]}` or substitute your array. The initial witness is optional. The chosen precision sets an absolute mesh of $10^{-8}$ by default. The search does not rely on the correctness of any singular value in the input. An existing result is compared against a fresh calculation, including the integer types. Use separate output paths for different inputs or precisions.

| Dimension | Lower bound on $K$ | Strict upper bound |
| ---: | ---: | ---: |
| 4 | 10.76912450 | 10.76912451 |
| 5 | 21.42815309 | 21.42815310 |
| 6 | 32.60045809 | 32.60045810 |
| 7 | 36.95971824 | 36.95971825 |
| 8 | 139.21973382 | 139.21973383 |
| 9 | 148.09555250 | 148.09555251 |
| 10 | 1057.01165926 | 1057.01165927 |

These are the free integer-direction examples, using the refined records at five and eight. The solver checks the full matrix inequality in the paper. It does not assume that the basis with worst least-squares amplification is the basis of smallest singular value.
