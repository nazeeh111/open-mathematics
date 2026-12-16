# Verification of the real six-row theorem

The [preprint](paper.pdf) proves the bound for real matrices with orthonormal columns and gives the equality classification. The proof uses ordinary mathematics, an exact rational calculation and a finite cover by closed boxes. None of the numerical exploration is used as evidence for the universal quantifier.

## Reproduce the paper and proof

Run from this directory with a C++17 compiler, Python 3.12 or later and a LaTeX installation including `amsart`, `booktabs`, `microtype` and `hyperref`.

```sh
python3 bundle.py
mkdir -p .build/replay
tar -xzf arxiv.tar.gz -C .build/replay
cd .build/replay/anc
python3 local.py
python3 examples.py
c++ -std=c++17 -O3 -Wall -Wextra -pedantic cover.cpp -o cover
./cover
```

[The builder](bundle.py) writes a compressed source archive with the top-level manuscript, pdfLaTeX settings and ancillary programs. It extracts the bytes into a fresh directory, runs three passes with shell escape disabled, checks the log and copies that PDF. The local build retained its source and logs under `.build/`. All ten pages were rendered with Poppler and inspected. The archive requires no network resources, external bibliography, figures or shell commands during typesetting.

### Rational calculation

[The small verifier](local.py) constructs the matrix of signed coefficients from intersections of triples. It checks each rational multiplier against all the required coefficients, its nonnegativity, its support, and the remaining adverse coefficient sum. In order, the columns are model, support size, maximum positive-side cost, maximum negative-side cost.

```text
A 10 9/5 23/5
B 12 112/25 893/120
C 13 179/64 49099/4800
```

The proof only needs each cost to be at most 11. A separate calculation using exact determinant updates reproduced all six values.

### Global calculation

[The cover verifier](cover.cpp) uses integer endpoints with outward rounding. Both children retain their common boundary. The only successful terminal cases are an interval exclusion or inclusion in one of the 28 images of the three regions of Proposition 3.2. An unresolved leaf is a failure. A zero determinant score at a large coordinate remains admissible. A small or vanishing minor can require the second branch of the test.

```text
nodes 4908373  depth 97
excluded 2453211  A 4  B 522  C 450
```

The 2,454,187 leaves give exactly twice that count minus one nodes. The run with Clang's undefined-behavior sanitizer and the optimized run from the extracted archive agreed. To repeat the additional check from the source directory, use

```sh
mkdir -p .build
clang++ -O3 -std=c++17 -Wall -Wextra -Werror -pedantic -fsanitize=undefined -fno-sanitize-recover=all cover.cpp -o .build/sanitized
.build/sanitized
```

### Independent interval replay

A fresh-context reviewer received the ordered-chart implication and wrote [a second verifier](independent/replay.cpp). This program divides squared entry intervals on 16 closed sign regions, uses scale $2^{30}$, constructs distances directly from intersections of triples and applies all six expansions of the determinant. Its [arithmetic and controls](independent/) are documented separately.

The complete [independent run](independent/outcome.txt) visited 214,080,964 nodes at depths up to 168. It excluded 107,022,337 leaves and placed the other 18,153 in the proved regions. All 16 trees closed. The different partitions make agreement on the covering statement the relevant test. The paper uses only the first verifier.

### Examples and controls

[The direct rational test](examples.py) computes the six-row Gram and each of the twenty selected Grams. It tests positive semidefiniteness by all principal minors. If a full-rank input is $V$, whitening columns is a congruence between $6V_J^{\mathsf T}V_J-V^{\mathsf T}V$ and $6U_J^{\mathsf T}U_J-I$. The script uses this fact to work with row weights and rational matrices.

The four equality classes have 10, 12, 12 and 13 nonsingular triples respectively. Every such triple is sharp. The other 112 frames include zero rows, duplicate rows, a full-spark Vandermonde matrix, perturbations on both sides of equality and 100 reproducibly chosen integer examples. Each has a strictly good triple. In a separate check of the model signs, each squared array allowed exactly the 32 sign assignments obtained by row and column sign changes.

### Why the minor identities matter

[A separate negative control](independent/mixing.py) rules out a tempting shortcut. Take $e=(1,0,0)$, $f=(1,1,0)$, $g=(1,1,1)$ and $z=(0,0,0)$. Use the five charts with row lists $(e,z,z)$, $(g,e,e)$, $(g,f,f)$, $(g,g,e)$ and $(g,g,g)$. They satisfy the ordering and maximum-volume bounds. Their signed minors are compatible with a single choice of weak signs.

Let $Q$ be the sum of the five squared-minor vectors. In the coordinate order of the paper,

$$
Q=(5,\,5,4,4,4,3,2,4,2,1,\,0,\,0,1,1,1,3,2,1,2,1).
$$

Direct calculation gives $\max_i(MQ)_i=-16$. The average $Q/5$ would therefore pass even the first alternative everywhere. But $Q_{11}=0$ would require $Q_5Q_9=Q_6Q_8$ by the first cofactor identity, and here $3\ne4$. Taking the convex hull of the squared-minor arrays before imposing the score tests introduces spurious points. To reproduce this check, run `python3 independent/mixing.py` from the source directory.

## Prior work and independent checks

The original [equation (2.6)](https://doi.org/10.1016/S0024-3795%2896%2900301-1), [RA-18](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/randomized-and-low-rank-approximation/RA-18/README.md), the manuscript linked there and the preprints in the bibliography were checked by statement. On 12 December 2026 the public search and the 18 branch heads inspected in this repository yielded no earlier resolution of this real case. The baseline was [3c949c3](https://github.com/nazeeh111/open-mathematics/commit/3c949c304c5c7cbe68f77486e54e9513f7a5d39a). Holden's structured real result covers up to five directions. His complex construction does not contradict this theorem.

Separate fresh-context Codex reviews reconstructed the spectral reduction, the equality argument and the computation. The interval review checked all masks, rational matrices and boundary cases, and prompted an explicit node limit in addition to the depth and width checks. These reviews are automated. This is a preprint, without a claim of human peer review.

## Linear certificates and eigenvalues

The revised manuscript describes a second way to check the finite implication. The [certificate format](certificate/) specifies the rows, tree and integer arithmetic. [Checker.lean](lean/GTZ/Checker.lean) proves that a successful tree implies the identical ordered covering statement used for the original interval proof. [Away.lean](lean/GTZ/Away.lean) proves the separation inequality from the rational estimates. The kernel independently checks a generated linear combination excluding counterexamples with $37/50\le x_{11}\le759/1024$ and rejects the same combination at the root. These tests alone leave the global computation open.

[Least.lean](lean/GTZ/Least.lean) identifies the Rayleigh minimum with the least real Gram eigenvalue. It proves attainment, takes the maximum over all injections, and connects that maximum to the weak and strict quadratic inequalities. These definitions and equivalences require no search.

## Lean 4 coverage

The [Lean project](lean/) formalizes the matrix reduction, ordered chart, all 28 masks, all 64 one-sided rational estimates, cofactor rigidity and the interval traversal. The [top-level implication](lean/GTZ/Result.lean) takes a single explicit numerical hypothesis `0 < GTZ.Grid.check 121`. It concludes that an injection of three rows gives a nonnegative quadratic form for every real vector. The same computation suffices for strictness with six distinct row directions and for the [four-class theorem](lean/GTZ/Classes.lean) under signed row permutations and orthogonal changes of column basis.

[Explicit orthonormal representatives of all four classes](lean/GTZ/Four.lean), their [pairwise inequivalence](lean/GTZ/Classes.lean) and [sharpness at every nonsingular triple of every listed chart](lean/GTZ/Canonical.lean) are unconditional kernel theorems. An [independent rational calculation](leverage.py) recovered the four [invariant values](lean/README.md#distinguishing-the-four-classes). The [control suite](lean/Controls.lean) also uses kernel reduction. It checks the three model boxes and guards against accepting an unresolved root box or changing either cutoff.

For this last check, let $q_J$ be the squared minors of any full-rank input before whitening. The squared norm of the $i$th row after whitening is $d_i=\sum_{J\ni i} q_J /\sum_J q_J$. Indeed, scaling that row of the whitened frame by $\sqrt{1+t}$ multiplies its Gram determinant by $1+t d_i$. Comparing the coefficient of $t$ in Cauchy–Binet gives the formula, since whitening rescales all squared minors by the same factor. Run `python3 leverage.py` for the six lengths and $\sum_i d_i^3$ in each case.

The [native Lean program](lean/Replay.lean) evaluates the arithmetic separately. Its output is never assumed as an axiom or imported via a compiler proof rule. The proof in the paper stands on [cover.cpp](cover.cpp) and [local.py](local.py). The [formal coverage guide](lean/README.md) documents the builds, statements and trust boundary.
