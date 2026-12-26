# Three-dimensional projections of Parseval arrays

Use Python 3.11 or later in the study directory, or in `anc/` of the extracted source archive. These programs need only the standard library.

```sh
python3 -B -O crowding/verify_profile.py crowding/examples/*.json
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
