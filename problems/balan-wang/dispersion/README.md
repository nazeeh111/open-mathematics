# Which sensor blocks stay weak under a change of gains?

Each row of an $n$ by $m$ matrix describes a sensor direction. Choose $m$ of them and measure the volume of the parallelepiped they span. The reference volume is the root mean square of the volumes of **all** such choices.

A certificate names at most $n$ blocks. It gives a number of bits $b$ such that under **every** positive gain change, one of the listed volumes is at most $2^{-b/2}$ times the reference after the same gain change. The winning block can change with the gains. An invertible coordinate change on the right also preserves the guarantee.

For example, the 24-dimensional case has 47 sensors and 16,123,801,841,550 possible blocks. One list of 47 gives $b>24$, so a listed volume falls below $1/4096$ of the reference. The check takes integer determinants of the listed blocks and of Gram matrices. It skips all other blocks.

Volume is a product of singular values. The phase retrieval question asks how small the **least** singular value must be. These volume bounds do not settle it.

## Run a check

Use Python 3.11 or later with the standard library. Run in the study directory, or from `anc/` in the extracted source bundle.

```sh
python3 -B -O dispersion/verify.py orbits/unit/random-4.json dispersion/records/random-4-fitted.json --require-bits 7.20
python3 -B -O dispersion/verify.py dispersion/large/mod-24.json dispersion/large/list-24.json --require-bits 24
python3 -B -O dispersion/large.py
python3 -B -O dispersion/audit_large.py
```

A positive output proves a decrease. A nonpositive one gives no decrease by that certificate. `--require-bits` makes the command fail when the lower bound is insufficient. Reported decimal lower bounds are rounded down.

## Make a list for your own array

Save a JSON object with a `rows` field, an array of $n>m\ge2$ nonzero integer rows of length $m$. Clear rational denominators first. The search assumes full spark, meaning every $m$ rows are independent. Verification only needs full column rank and nonzero volumes on the list. A zero determinant already supplies a zero volume, and needs no list.

```sh
mkdir -p .runs
python3 -B -O dispersion/compact.py orbits/unit/random-4.json .runs/direct.json
python3 -B -O dispersion/verify.py orbits/unit/random-4.json .runs/direct.json
python3 -B -O dispersion/compact.py orbits/unit/random-4.json .runs/fitted.json --trial tilt/records/random-4.json
python3 -B -O dispersion/kernel.py dispersion/large/mod-16.json .runs/quick.json
python3 -B -O dispersion/verify.py dispersion/large/mod-16.json .runs/quick.json
```

* `compact.py` begins with gains that put all rows at the same length. It uses conditional inclusion probabilities to build one block at a time and attempts one improving replacement per block. Set `--moves 0` to skip that step, or increase the count to search further.
* `kernel.py` produces the same direct list as `--moves 0` by updating a matrix after each choice. Use `--equal-weights` to start from the original row lengths. This can reduce integer sizes on new inputs.
* `--trial` uses squared gains and an approximate distribution from the companion minimum-volume optimizer. The row coordinates must agree exactly, including any normalization. A successful certificate does not require the trial to be optimal. The `tilt/records` directory supplies the trial files used here. The optimizer is distributed separately in the companion study.
* The constructors never overwrite a different answer. Choose a new path to compare methods. Both direct paths search a polynomial number of blocks. The companion optimization enumerates all blocks. Section 7 of the paper gives a separate high-cost existence algorithm with a worst-case guarantee. Only the actual checked savings are claimed for the practical methods.

## Understand the record

Labels start at zero in files and at one in the first figure. The `format` is `uniform-volume-1`. Each member of `contacts` stores a sorted `block` of $m$ distinct row labels, a vector of $n$ positive integer `weights` and an integer `mass` greater than zero. The trial weights are squared gains applied to the original row coordinates. The masses are normalized to sum to one.

For a block $B$ and unknown squared gains $v$ define

$$
d_B(v)=\binom{n}{m}\frac{\det(X_B)^2\prod_{i\in B}v_i}
                              {\det(X^\top\operatorname{diag}(v)X)}.
$$

This is squared volume divided by mean squared volume. The function $\log_2 d_B$ is concave in the logarithms of the gains $v$. At the trial weights its slope is the block indicator minus the inclusion probabilities under the squared-volume distribution. The checker uses deletion determinants to compute these probabilities. It averages tangent bounds using the supplied masses. When the slopes cancel, a constant upper bound results. Otherwise the checker charges the largest possible slope cost in a finite box, and adds the loss from shortening any larger gaps between log weights. See Section 8 of the paper. A negative upper bound on the average log implies at least one small volume.

The `--bits` option chooses 8 through 256 fractional binary digits for log enclosures. It defaults to 48. Gram masses, slopes and their cancellation use exact integer and rational arithmetic independently of this setting. Very large custom inputs can encounter the local Python interpreter's limit for decimal integer conversion.

## Why the conditional updates are exact

Let $F$ be the required labels, $J$ the remaining free ones, $r=m-|F|$, and let $a_i/d_i$ be the trial squared gains on $J$. Write $D=\prod_{i\in J}d_i$. Omit the common gains on $F$. For a tuple $S$ write $[S]$ for its determinant in the given row order, and write $w_T=\prod_{i\in T}(a_i/d_i)$ with the product taken over the individual ratios. Store

$$
Z=D\sum_{|T|=r}[F,T]^2 w_T,\qquad
H_{ij}=D\sum_{|T|=r-1}[F,T,i][F,T,j]w_T,
$$

where the sets $T$ are in $J$ and appear in increasing order. Set $H=0$ when $r=0$. Each summand is an integer, and $H_{ki}$ is divisible by $d_k$ because terms with $k\in T$ vanish. The inclusion probability at label $k$ is $a_k H_{kk}/(d_k Z)$.

Initially $Z$ is a scaled Gram determinant and $H$ is the corresponding scaled matrix $X\operatorname{adj}(X^\top W X)X^\top$ by Cauchy–Binet. The program eliminates the Gram block of a bordered matrix using integer trial weights, then removes the common power of their scale. Given $F$, restrict free rows to a basis of the common kernel of the required rows. This multiplies all relevant determinants by the same factor. In these coordinates $H/Z$ is the matrix of row pairings with the inverse of the remaining weighted Gram matrix.

Put $u_i=H_{ki}/d_k$. For a feasible decision concerning $k$, on the remaining labels the updates are

| Decision | New mass $Z'$ | New matrix $H'$ |
| --- | --- | --- |
| Require $k$ | $u_k$ | $(Z'H-d_k uu^\top)/Z$ |
| Forbid $k$ | $(Z-a_k u_k)/d_k$ | $(Z'H+a_k uu^\top)/Z$ |

The first pairing update follows by projecting off row $k$ in Gram coordinates. For the second, subtract its weighted outer product from the Gram matrix and use the rank-one inverse identity. In both cases the mass formula follows by splitting the sum for $Z$ according to membership of $k$. The factor $d_k$ disappears from the product on free labels. The defining sums show that every division is exact. The implementation checks every remainder. A test compares all entries with the defining determinant products on all feasible faces of a five-row array.

## Reproduce the tables

```sh
mkdir -p .runs
python3 -B -O -m unittest discover -s dispersion
python3 -B -O dispersion/measure.py --rebuild .runs/small > .runs/bounds.csv
cmp .runs/bounds.csv dispersion/bounds.csv
diff -r .runs/small dispersion/records
python3 -B -O dispersion/audit.py
python3 -B -O dispersion/large.py --rebuild .runs/large --resume
diff -r .runs/large dispersion/large
python3 -B -O dispersion/audit_large.py
python3 -B -O dispersion/check_tables.py
```

`large.py` without `--rebuild` checks saved outputs. With `--rebuild` it constructs the modular arrays directly from the formula and regenerates the lists. Add `--dimension 16` for one case. `--resume` rechecks completed records and continues with the remaining dimensions. For a full independent regeneration use a fresh directory. The optional `--reference` switch uses repeated elimination instead of the rank-one updates and may be slower.

The small audit expands exterior products for 8,281 blocks, recomputes inclusion masses and checks all 247 entries across 26 lists. The large audit uses characteristic polynomial recursions for determinants and adjugates and checks the centered modular input formula. Both audits use repeated squaring to bound logarithms independently of the primary checker. `check_tables.py` also reads the paper source to compare the labels, plots and table with the certificates.

The Lean 4 module `Dispersion.lean` checks twelve finite proof steps. With the pinned `lean/` directory prepared, run `lake build` and `lake env lean ../dispersion/Dispersion.lean` from that directory. The analytic proof, limiting argument and numerical programs are outside the Lean module.
