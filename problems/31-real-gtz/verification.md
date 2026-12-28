# Verification of the real six-row theorem

The [preprint](paper.pdf) and [Lean theorem](lean/GTZ/Theorem.lean) prove the bound for real $6\times3$ matrices with orthonormal columns and classify all equality cases. The paper proves local rigidity by counting row exchanges. Its global step uses an exact cover by closed boxes. Lean checks a separate cover by integer identities. None of the numerical exploration is used as evidence for the universal quantifier.

[Lean verification](#lean-4-verification) · [Formal statements](lean/GTZ/Theorem.lean) · [Complete verification script](verify.sh) · [Certificate data](certificate/)

[SHA-256 checksums](SHA256SUMS) cover the TeX source, PDF, submission archive, compressed proof tree and interval replay logs. The [audit transcript](lean/axioms.txt) records the public types and all 21 guarded dependencies.

## Reproduce the paper and proof

Run from this directory with a C++17 compiler, Python 3.12 or later and a LaTeX installation including `amsart`, `booktabs`, `microtype`, `tikz` and `hyperref`.

```sh
python3 bundle.py
mkdir -p .build/replay
tar -xzf arxiv.tar.gz -C .build/replay
cd .build/replay/anc
python3 exchange.py
python3 local.py
python3 examples.py
c++ -std=c++17 -O3 -Wall -Wextra -pedantic cover.cpp -o cover
./cover
```

[The builder](bundle.py) writes a compressed source archive with the top-level manuscript, pdfLaTeX settings and ancillary programs. It extracts the bytes into a fresh directory, runs three passes with shell escape disabled, checks the log and copies that PDF. Each run retains extracted sources and logs under `.build/`. Two independent extractions produced identical PDF and archive bytes with pdfTeX 1.40.29 (TeX Live 2026). All fifteen pages were rendered with Poppler and inspected. The ten-page argument is followed by two appendices. The final revision makes the orthonormality assumption explicit in Lemma 2.1 and explains why the union of the two children retains every feasible point. Both theorem statements, both propositions, all eleven numbered equations, the bibliography, the four ancillary programs and the proof library in `lean/` are unchanged. Each figure was also checked in grayscale. The four diagrams are drawn in TikZ within the manuscript. No external figures, bibliography, network resources or shell commands are needed for typesetting.

Figure 1 uses the exact squared coordinates $1,1,1,5,5,5$ and $1,1,5,25,5,5$, with the chosen coordinates first. Their sums give $3/18=7/42=1/6$. Figure 2 lists each of the twenty triples once. Corresponding grid cells give complementary triples at distances one and two from the top. Figure 3 displays all 54 squared entries and cofactors of the three models. Recomputing these values gives 9, 11 and 12 nonzero cells. Adding the top minor gives support sizes 10, 12 and 13. In Figure 4 the two allowed intervals are $[-4/5,-1/5]$ and $[1/5,2/5]$, so the smallest interval containing both is $[-4/5,2/5]$.

### Check the row-exchange proof

The exact hand calculation in Section 3 uses the following facts.

* Two distinct noncomplementary triples have four common neighbors. If $A$ sums over one-row exchanges and $P$ takes complements, then $A^2=9I+4A+4AP$.
* For the coefficient matrix $M$ of the twenty determinant tests, write $N=M-126I$. The identity $N^{\mathsf T}N=4212I-3888P+1640J$, with $J$ the all-ones matrix, gives $\|Nh\|\le90\|h\|$ on vectors whose entries sum to zero. This is also checked by the Lean kernel.
* On the support of a model, $Mr=0$ coordinate by coordinate for its vector $r$ of squared minors. The sums of the negative parts off the supports are 360, 504 and 441. Dividing by the least positive model square always gives at most 1140.
* The first estimate of Lemma 3.1 gives $|q_i-r_i|\le60t^2$ on the support without assuming that the active magnitudes are large. This justifies equation (11) in the second covering argument. Once the magnitudes exceed $3/5$, the stronger magnitude estimate and cancellation give $t\le280t^2$. The cover supplies $t\le1/400$, so $t=0$.

The optional [short verifier](exchange.py) checks all 400 matrix entries, the pattern data, the relevant products and the constants using the standard library. It checks the polynomial identities on $\{-1,0,1\}^9$. Each variable has degree at most two, so successive univariate interpolation proves the identities for arbitrary entries. This check is independent of the global subdivision.

[Exchange.lean](lean/Exchange.lean) proves the two opening identities and the local argument. Its six guarded axiom lists permit only propositional extensionality, classical choice and quotient soundness. The main Lean theorem uses the original multiplier proof below. The [two local proofs](lean/README.md#following-the-row-exchanges-in-the-paper) conclude the same equality of all twenty squares.

### Check the exact question and the boundary cases

The [additional Lean file](independent/Referee.lean) defines eigenvalues by the equation for a nonzero eigenvector. It uses the proved library to obtain one triple with the largest least eigenvalue, proves strictness for six distinct row lines, and rules out a negative direction for each of the twenty triples. A final check disproves the stronger universal strict inequality. After building `GTZ.Theorem`, run from the problem directory

```sh
(cd lean && lake env lean -DwarningAsError=true ../independent/Referee.lean)
```

The [boundary tests](independent/Boundary.cpp) use the functions of the interval verifier directly. The following commands require a C++17 compiler with the undefined-behavior sanitizer.

```sh
mkdir -p .build/boundary
sed '/^int main()/,$d' cover.cpp > .build/boundary/cover-functions.inc
c++ -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all -I.build/boundary independent/Boundary.cpp -o .build/boundary/test
.build/boundary/test
```

The tests compare all twenty neighbor lists and all $2^{20}$ possible sets of active minors with a separate construction. They check both signs at the cutoffs, 353,925 small interval lifts, rounding near integer squares and multiples of the denominator, and the survival of the three ordered equality examples. These tests check the implementation. The proof of coverage still requires the full calculation in Appendix A or the separate Lean proof in Appendix B.

### Rational calculation

[The small verifier](local.py) constructs the matrix of signed coefficients from intersections of triples. It checks each rational multiplier against all the required coefficients, its nonnegativity, its support, and the remaining adverse coefficient sum. In order, the columns are model, support size, maximum positive-side cost, maximum negative-side cost.

```text
A 10 9/5 23/5
B 12 112/25 893/120
C 13 179/64 49099/4800
```

This version of the local argument needs each cost to be at most 11. A separate calculation using exact determinant updates reproduced all six values.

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

The complete [independent run](independent/outcome.txt) visited 214,080,964 nodes at depths up to 168. It excluded 107,022,337 leaves and placed the other 18,153 in the proved regions. All 16 trees closed. The different partitions make agreement on the covering statement the relevant test. Appendix A uses the first interval verifier. Appendix B explains the separate Lean certificate.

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

On 27 December 2026 a follow-up search checked titles and statements across 30 public branch heads, including 2,935 distinct Markdown, TeX and reStructuredText files by Git object ID. The [main revision inspected](https://github.com/nazeeh111/open-mathematics/tree/a1a01bf5d413b0854f137f0928d1dec979479ea6) contains the [16 December kernel proof](https://github.com/nazeeh111/open-mathematics/commit/0aedf11894684cc80cd5765a74d020945b743bcd). Some summaries still described the earlier conditional reduction. The statements in `GTZ/Theorem.lean` distinguish those versions.

### Independent proof of the bound

[Acevedo, Blekherman, Debus, Lee and Riener, Theorem 3.30](https://arxiv.org/abs/2612.26932v1) give another proof. Their matrix is $A=U^{\mathsf T}$, so $AA^{\mathsf T}=I_3$ and the selected column block $A_J=U_J^{\mathsf T}$ has the same singular values as $U_J$. Squaring their conclusion gives the precise threshold here. The [detailed six-row proof](https://github.com/TheNitromeFan/locally-psd-gtz/blob/1c2d58b854b8131e30ef0b352bb5326d8f626ec9/gtz/6-3/proof.tex) is dated 30 November 2026. The arXiv preprint was submitted on 16 December. [RA-18](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/randomized-and-low-rank-approximation/RA-18/README.md) records both proofs. No priority claim is needed.

The companion proof gives the case split behind the arXiv sketch. A strict counterexample remains strict under sufficiently small perturbations followed by column normalization. The explicit perturbation avoids the zeros of the shifted determinants and a quartic in the minors. For each of ten complementary pairs, the middle eigenvalue of one Gram matrix then lies below $1/6$, between $1/6$ and $5/6$, or above $5/6$. Complementation sends that eigenvalue to one minus itself. This gives $3^{10}=59{,}049$ assignments. As a separate count, for each permutation of the six labels follow its cycles on the ten pairs. A cycle that returns the chosen triple to itself permits three values. One that returns its complement permits only the middle value. Multiplying over cycles and summing over the 720 permutations gives 139,680 fixed assignments, hence 194 orbits by Burnside's lemma.

All ten checks in [Lee's six-row suite](https://github.com/TheNitromeFan/locally-psd-gtz/tree/1c2d58b854b8131e30ef0b352bb5326d8f626ec9/gtz/6-3/verification) passed on 27 December. The 192 linear exclusions leave two orbits. For one the degree-six identity reduced to zero both modulo the Plücker relations and after substituting a generic nine-variable chart. For the other the two degree-ten checks agreed on 1,092 coefficient identities from 990 multiples of ordinary Plücker quadrics. The positive quartic-square term makes the latter identity impossible for a generic strict counterexample. The companion proof supplies a sharp example. Our proof retains equality through the cover to classify all extremizers. This comparison concerns only $(6,3)$.

To reproduce the external checks, run the following in a fresh copy of `TheNitromeFan/locally-psd-gtz` at commit `1c2d58b854b8131e30ef0b352bb5326d8f626ec9`.

```sh
python3 -I -S -B gtz/6-3/verification/verify_all.py
```

## Lean 4 verification

The [public statements](lean/GTZ/Theorem.lean) give the bound for every real $6\times3$ isometry, strictness for six distinct nonzero row directions and equality on exactly four disjoint orbits. They also prove that every nonsingular triple on an equality frame has least singular value $1/\sqrt6$. [Least](lean/GTZ/Least.lean) identifies the Rayleigh minimum with the least Gram eigenvalue. [Singular](lean/GTZ/Singular.lean) establishes its nonnegative square root as the least singular value. [Audit](lean/Audit.lean) checks both the coordinate formulation and a three-element set of row labels that works for every real test vector. It also guards the axiom lists.

The 28 December 2026 replay rebuilt all 103 certificate blocks, the root and the public theorem. The [audit](lean/Audit.lean), [acceptance tests](lean/Acceptance.lean), [certificate controls](lean/CertificateControls.lean) and [interval controls](lean/Controls.lean) passed with warnings treated as errors. A separate import checked the three-element subset statement and ruled out a strictly negative direction for every triple. The 21 axiom reports matched the [recorded transcript](lean/axioms.txt) byte for byte.

With Lean 4.19.0 and the [pinned dependencies](lean/lake-manifest.json), run from this directory

```sh
(cd lean && lake exe cache get)
./verify.sh
```

Only Python and Lean are needed for this command. The Lean-only build in the [proof guide](lean/) does not regenerate data or call the search. The verification script additionally checks each integer coefficient, tests faulty inputs and compares the regenerated Lean files byte for byte. [Theorem](lean/GTZ/Theorem.lean) applies [the checker](lean/GTZ/Checker.lean) to the [root theorem](lean/GTZ/Generated/Root.lean). The resulting proof has only the standard dependencies `propext`, `Classical.choice` and `Quot.sound`.

### Two proofs of the finite cover

Both computations establish the same [ordered cover](lean/GTZ/Boxes.lean). The paper uses the interval search described above. The kernel proof uses a different subdivision and exact linear combinations. In particular, the older conditional statements with the premise `0 < GTZ.Grid.check 121` remain available as a separate route. The unconditional proof establishes `GTZ.BoxCover` directly. It makes no claim that the kernel evaluated the original traversal or its node count.

| Quantity | Interval proof | Lean certificate |
| --- | ---: | ---: |
| Binary branches | 2,454,186 | 1,009 |
| Leaves | 2,454,187 | 1,010 |
| Maximum branch depth | 97 | 123 |

To check the [certificate](certificate/cover.txt.gz), take a hypothetical point outside the 28 regions. At a score branch, a nonpositive score satisfies the first alternative. A positive score forces both inequalities of the second alternative. Keeping the extra restriction that the score is nonnegative in this second child removes redundant cases without dropping the zero boundary. The [separation inequality](lean/GTZ/Away.lean) rules out small total inactive mass as soon as the first alternative holds on the support.

The [independent integer audit](certificate/audit.py) reconstructs the coefficients using triple intersections. It counts 117 score branches, 892 coordinate splits and 17,373 proved bounds. With the leaf contradictions this gives 18,383 identities and 1,286,119 nonnegative multipliers. The [exporter](certificate/emit.py) writes 103 proof blocks and one root. Each branch and each interface between modules is checked by the kernel. No computed boolean from the search is imported as a theorem. [Format, regeneration and tests](certificate/)

### Checks of the four orbits

[Explicit orthonormal representatives](lean/GTZ/Four.lean), [pairwise inequivalence](lean/GTZ/Classes.lean) and [sharpness at each nonsingular triple](lean/GTZ/Canonical.lean) are independent of the global calculation. A separate [rational calculation](leverage.py) reproduces the [four invariant values](lean/README.md#distinguishing-the-four-classes).

For this last check, let $q_J$ be the squared minors of any full-rank input before whitening. The squared norm of the $i$th row after whitening is $d_i=\sum_{J\ni i} q_J /\sum_J q_J$. Indeed, scaling that row of the whitened frame by $\sqrt{1+t}$ multiplies its Gram determinant by $1+t d_i$. Comparing the coefficient of $t$ in Cauchy–Binet gives the formula, since whitening rescales all squared minors by the same factor. Run `python3 leverage.py` for the six lengths and $\sum_i d_i^3$ in each case.

The optional [native interval replay](lean/Parts.lean) matched [all 1,588 subtree counts](lean/frontier-counts.txt) from the C++ verifier. With 2,099 initial nodes the total was 4,908,373. The [saved logs and comparison](lean/README.md#comparing-the-original-interval-subtrees) make this check reproducible. The kernel proof uses the separate integer identities above. It takes no input from the interval logs or native evaluation.
