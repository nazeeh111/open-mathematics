# Projections, row deletions and volumes of Parseval arrays

Use Python 3.11 or later in the study directory, or in `anc/` of the extracted source archive. These programs need only the standard library.

```sh
python3 -B -O crowding/verify_profile.py crowding/examples/*.json
python3 -B -O crowding/verify_distances.py crowding/deletions/*.json
python3 -B -O -m unittest discover -s crowding
```

In the repository, `python3 -B -O replay.py projections` also compares the example directions with the previously certified frames and regenerates each output. An example of a new run is

```sh
python3 -B -O crowding/profile_frames.py certificates/frames/m4.json --save result.json
python3 -B -O crowding/verify_profile.py result.json
```

Supply `"format": "integer-directions"` or `"format": "bw-direction-v1"` and a list `rows` of $2m-1$ nonzero integer vectors of length $m$, with $m\ge3$. The generator rejects a singular square block. Use `--digits` to change the number of decimal places. Without `--save` the generator writes JSON to standard output. An existing output is compared byte for byte and left unchanged. The computation enumerates all projections and all square blocks. The number of row sets grows exponentially.

## Frame and scores

The programs first normalize the input directions to form unit rows $U_i$. They analyze the different array $A=U(U^\top U)^{-1/2}$, which has orthonormal columns. A certificate for $U$ need not give the same interval for $A$. The $X=\sqrt m A$ in the article has the same sampling probabilities and angles as $A$. Here the score is for $A$.

The `omega` interval means `lo/den < omega <= hi/den`. Its witness lists zero-based row indices in increasing order. The angular intervals are closed pairs of integers divided by `angular.den`. With $G$ of size $m-3$, project the remaining rows off the span of $G$. Denote the sine of the angle of two projected lines by $s_{ij}$. The program computes

* the largest number $k$ of lines separated pairwise by $s_{ij}\ge 1/\sqrt m$,
* the count of row sets for each $k$ and its probability for $G$ sampled with weight $1/\sqrt{\det(A_G A_G^\top)}$,
* the mean of $k$ and the mean of $m^{-2}\sum_{i\ne j}s_{ij}^{-1}$ under that law.

Small examples from the earlier Euclidean designs, after column whitening, give the following values. The displayed decimals are rounded. The JSON files contain the bounds.

| Source | Blocks | Projections | Score | Mean packing size | Mean reciprocal energy |
| --- | ---: | ---: | ---: | ---: | ---: |
| [4](examples/m4.json) | 35 | 7 | 0.12990080 | 6.000000 | 2.147546 |
| [6](examples/m6.json) | 462 | 165 | 0.04282555 | 7.898516 | 1.890502 |
| [8](examples/m8-refined.json) | 6,435 | 3,003 | 0.01005886 | 9.006179 | 1.811821 |

These finite examples test the computation. They give no evidence that the hypothesis $\omega\ge c m^{-2}$ can be sustained with $c>0$ in unbounded dimensions. The conclusion in the article concerns a sequence with that hypothesis.

## Two arithmetic methods

Write $p_S=\det(A_S A_S^\top)$ including $p_\varnothing=1$. For a maximal set $B$, $p_B$ is proportional to the squared integer determinant divided by the product of squared row lengths before normalization. The generator computes these determinants by Laplace expansion. At smaller sizes it uses
$$
\sum_{i\notin S} p_{S+i}=(m-|S|)p_S .
$$
Indeed $p_{S+i}/p_S$ is a squared projected length and the frame operator is the identity. Computing the recursion down to the empty set gives the common denominator. The angle follows from
$$
s_{ij}^2=\frac{p_{G+i+j}p_G}{p_{G+i}p_{G+j}} .
$$
The maximum separated size is found by branching on inclusion or exclusion of a vertex in the graph of pairs below threshold.

For a block $B$ let $H=A_B A_B^\top$. The inverse trace is $\sum_{i\in B}p_{B-i}/p_B$. Its reciprocal bounds the least eigenvalue from below and can settle the lower test. Otherwise, sum the $p_S$ for $S\subseteq B$ of each size to get all coefficients of $\det(z I+H)$. Strict positivity of every coefficient after substituting $z-t^2$ is equivalent to $\sigma_{\min}(A_B)>t$. In one direction factor the polynomial. In the other direction a nonpositive shifted eigenvalue gives a nonnegative real root. A decreasing upper endpoint permits skipping every block previously proved above its lower neighbor. The `trace_passes` field reports the generator's work only.

The verifier imports no generator code. It constructs $U^\top U$ and checks the positive definiteness of $U_B^\top U_B-t^2 U^\top U$ by integer elimination. An initial fast test divides all entries by a common power of two, rounds down and subtracts the dimension on the diagonal to dominate the rounding error. If this sufficient test fails, the original matrix is tested. The upper witness uses the original matrix. For the geometric checks the verifier solves for the inverse column Gram matrix over rationals and computes Schur complements of the unnormalized row Gram matrix in the resulting metric. The residual entries give cosines by dividing by the two residual lengths. It enumerates subsets in descending cardinality to verify the packing numbers. For speed the verifier clears all minors simultaneously by the product of the squared input lengths times $\det(U^\top U)$. Indeed, write $X_0$ for the integer directions. The complementary minor identity expresses each minor of $(U^\top U)^{-1}$ as a signed complementary minor of $U^\top U$ divided by its determinant. By Cauchy–Binet the complementary minor has denominator dividing the product of the squared input lengths. Multiplication by $X_0$ and its transpose preserves the common denominator. The verifier checks exact divisibility during elimination.

All nonrational sums use integer square roots at higher precision than the output with errors rounded outwards. The verifier checks the actual enclosures and counts, independently of the generator's shortcut count.

The output denominator is $d$. At a successful score test $\omega>1/d$. Every sine used is at least $\omega$, since multiplying by the projected length of one of the unit-bounded rows gives its distance to the span of the other rows in that projection and this distance is at least $\omega$. Thus the energy is at most $(m+2)(m+1)d/m^2$. The generator uses square-root scale $L=10^6 d(d+m+2)$. Each reciprocal volume and reciprocal sine is at least one, so its integer lower and upper approximations differ by a factor at most $1+1/L$. Products and normalization lose at most $(1+1/L)^3$. This keeps the unrounded uncertainty below one output unit. The verifier uses an integer multiple of this scale, so its enclosures nest inside the original ones.

## Distances before and after deleting a row

The distance experiment uses the same column whitening as the angle computation. Here $X=\sqrt m A$, and $K$ has $m-h$ rows. Use a positive rational threshold $a$, with default one.

```sh
python3 -B -O crowding/distances.py crowding/examples/m4.json --threshold 3/4 --save distances.json
python3 -B -O crowding/verify_distances.py distances.json
```

For each nonempty $K$ of size below $m$, $r_{K,j}$ is the distance of row $j$ from the span of the other rows in $K$. Its square equals $m p_K/p_{K-j}$. Each level reports the histogram of the number of rows with $r_{K,j}\ge a$, both as literal counts and as probabilities under the reciprocal volume law. For sets with two or more indices we also count ordered triples $(K,i,j)$ with distinct $i,j$ in $K$ such that $r_{K,j}\le a/2$ and $r_{K-i,j}\ge a$. The probability samples $K$ by reciprocal volume and then samples a uniform ordered pair. In the [dimension-eight example](deletions/m8-refined.json) there are 4,100 such triples at level one. Their combined probability is between 0.0578314 and 0.0578315.

Write $W_h$ for the average of $p_K^{-1/2}$ on level $h$, including $W_m=1$. The reported ratios are
$$
  R_{h,m}=\frac{m W_{h+2}}{h W_h}=\frac{S_{h+2}}{h S_h}\qquad (1\le h\le m-2).
$$
The $S_h$ in the [paper](../crowding.pdf) use volumes for $X$. The extra $m$ in the first expression accounts for that scaling. Every probability and ratio is enclosed by two integers divided by `den`. A finite comparison of these ratios cannot certify or refute the asymptotic hypothesis in the paper.

| Input after whitening | Nonempty short sets | Ordered deletion tests | $R_{1,m}$ | $R_{2,m}$ |
| --- | ---: | ---: | ---: | ---: |
| [4](deletions/m4.json) | 63 | 252 | 1.69735 | 1.05088 |
| [6](deletions/m6.json) | 1,023 | 14,300 | 1.72514 | 1.17010 |
| [8](deletions/m8-refined.json) | 16,383 | 499,800 | 1.68360 | 1.23645 |

The generator uses the same maximal determinants and downward recursion as the angular profiler. The [separate verifier](verify_distances.py) starts with the column Gram inverse from the score checker, traverses subsets in increasing index order and obtains every principal minor by integer Schur complements. It checks full spark, compares the distance thresholds by cross multiplication, and recomputes the event probabilities and ratios. The direction arrays in these reports are the inputs. Use the score record for an independent comparison of those inputs with the optimized designs.

To bound the numerical error let $d$ denote the output denominator. Each $p_K^{-1/2}\ge1$ is rounded down at scale $10^5(m+1)d$, with the next integer as an upper bound. Thus each weighted ratio is enclosed by bounds differing by a factor at most $(1+1/(10^5(m+1)d))^2$ when its numerator is positive. The probabilities are at most one and the ratios are at most $m$ because adding rows cannot increase the volume when every row has length at most one. The verifier uses an integer multiple of the scale, and insists on enclosures of width at most two output units.
