# Choosing a row to project away and a row to delete

This program searches every ordered pair of different rows in a supplied critical real frame. It certifies the best worst-case lower Lipschitz constant after reducing the dimension by one. It also checks the two reciprocal-volume ratios from Section 6 of the accompanying paper. Use Python 3.11 or later. No third-party packages are required.

## Reproduce a result

Run these commands in the study directory or in the extracted archive under `anc/`. The first example verifies the complete saved record, including the original block bounds and the restricted arrays.

```sh
python3 -B -O volumes/verify.py volumes/examples/m5-refined.json
python3 -B -O volumes/restrict.py certificates/frames/m5-refined.json --checkpoint .runs/pairs --save candidate.json
python3 -B -O volumes/verify.py candidate.json
python3 -B -O -m unittest discover -s volumes
```

Pass `volumes/examples/*.json` to the verifier for all three records. The example files embed all the integer rows, so each file can be checked independently of its origin. In a repository checkout `python3 -B -O replay.py restrictions` also recomputes all three files from the original frame records and compares their bytes.

Use a JSON input tagged `integer-directions`, `bw-direction-v1` or `bw-parseval-profile-v1` in the `format` field. The `rows` field contains $2m-1$ nonzero integer rows of size $m\ge5$. Pass `--digits N` for a denominator of $10^N$. Increase $N$ if any lower endpoint would be zero. Use distinct output names for different inputs, modes and precisions. Existing outputs must agree byte for byte. Each ordered pair gives one private checkpoint below a directory keyed by the input and settings. Rerun the same command after interruption. An integrity check detects accidental changes. Use a fresh checkpoint directory if a file is damaged. Resumed results remain unverified until the separate checker passes. The final verifier does not depend on any checkpoint.

## Normalization and interpretation

The default mode first makes each row a unit vector, then whitens the columns. With `--raw` it whitens the integer matrix itself, preserving differences in row scale. The certificate tags distinguish the two conventions. Both modes therefore evaluate an array $A$ with orthonormal columns. All certified scores use Euclidean amplitude errors and signal distance modulo a common sign.

For a pair $(i,j)$, require the signal to be perpendicular to row $i$ and remove rows $i$ and $j$ from the measurements. In orthonormal coordinates on the kernel of row $i$, whiten the resulting columns. The program never separately renormalizes the remaining rows. Equivalently, in the column space of $A$ keep only vectors whose $i$th coordinate is zero, delete both coordinates and take an orthonormal basis. The result has dimension $d=m-1$ and $2d-1$ rows. It is full spark and has score at least $\omega(A)$.

Rows have zero-based indices. The fields `pivot` and `omit` refer to the input. Each `witness` uses the current array’s numbering, with retained rows in their original order. With `den` equal to $D$, the score lies in $(\mathrm{lo}/D,(\mathrm{lo}+1)/D]$. The list `top_bin` contains all pairs in the highest occupied interval. It can isolate an exact optimizer within this search when there is one pair in the interval. Multiple pairs in an interval may have different exact scores.

In dimension $d$ let $S_h$ be the average reciprocal volume of $d-h$ rows after multiplying the whitened array by $\sqrt d$. The array `ratios` encloses $R_1=S_3/S_1$ and $R_2=S_4/(2S_2)$, using closed intervals with denominator $D$. The fields `minimum_gap` and `maximum_gap` enclose the extrema of $R_2-R_1$ over the restrictions. The gap is a diagnostic for a sequence of designs. Its sign at any one size has no established implication about the asymptotic stability of a family.

| Input | Pairs | Square blocks tested | Best restricted score | Pairs in top interval |
| --- | ---: | ---: | ---: | ---: |
| [5](examples/m5-refined.json) | 72 | 2,646 | $(0.0972395902,0.0972395903]$ | 1 |
| [6](examples/m6.json) | 110 | 14,322 | $(0.0547705986,0.0547705987]$ | 1 |
| [7](examples/m7.json) | 156 | 73,788 | $(0.0421837777,0.0421837778]$ | 78 |

The first two winners are $(5,0)$ and $(6,0)$. The block totals include the original array. These are maxima over the finite pair lists. The dimensions of the three reduced arrays are four, five and six. Neither the dimension nor individual row normalization agrees with an unrestricted search in the input dimension.

## How to check it

The search uses the integer squared-minor recurrence and shifted polynomial score test in the [projection code](../crowding/profile_frames.py). For $p_S=\det(A_S A_S^\top)$ the minor of the new row Gram matrix on a retained set $S$ equals
$$
 \frac{p_{S+i}-p_{S+i+j}}{p_{\{i\}}-p_{\{i,j\}}}.
$$
The proof in the paper uses inclusion-exclusion on maximal row sets. A mask for more than $m$ rows has zero determinant.

The [verifier](verify.py) constructs integer kernel coordinates by eliminating a nonzero entry of the pivot row. Original squared row lengths supply the rational denominators in the default mode. It uses the [column Gram checker](../crowding/verify_profile.py) to test each lower bound and the upper witness. It recomputes row determinants by fraction-free elimination and sums over all supersets of the needed sets directly. With square-root scale $L$ it bounds $1/\sqrt{p_S}$ by successive integers divided by $L$. Each term is at least one, so the relative uncertainty in each sum is at most $1/L$. Each ratio is at most $d$ by monotonicity of row volumes in a Parseval frame. Using $L=10^5(d+1)D$ makes the unrounded width less than one output unit. The verifier uses $10^6 L$ and checks that the finer enclosures lie in the recorded intervals, whose widths are at most two units. It checks the full list of ordered pairs, both gap summaries and the top interval.
