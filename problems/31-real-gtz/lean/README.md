# Lean 4 verification

This project accompanies [Selecting three rows from six in a real isometry](../paper.pdf). It uses Lean 4 and mathlib v4.19.0. The [manifest](lake-manifest.json) pins mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

## Public results

[Theorem.lean](GTZ/Theorem.lean) is the entry point. All the following declarations are in namespace `GTZ`. The matrix hypothesis is exactly $U^{\mathsf T}U=I_3$ over the reals. Neither a bound on the number of directions nor an arithmetic success hypothesis appears in the unrestricted theorem.

| Theorem | Content |
| --- | --- |
| `real_six_three` | The squared bound, strictness, unique orbit and all nonsingular equality triples |
| `singular_values` | The same conclusions in singular values with threshold $1/\sqrt6$ |
| `sharp_value`, `sharp_singular` | The two thresholds are attained minima over real isometries |
| `selection`, `strict_injection` | One injection works simultaneously for every vector, with strictness on nonzero vectors under the six-line hypothesis |
| `equality`, `equality_normal_form` | The four disjoint orbits and the equivalent signed chart description |
| `attainment` | If $m(U)=1/6$, every nonsingular row selection has least Gram eigenvalue $1/6$ |
| `Family.occurs`, `Family.unique`, `orbit_sharp` | Existence, inequivalence and sharpness of the four classes |

[Least](GTZ/Least.lean) minimizes the quadratic form on the unit sphere, proves the minimizer is an eigenvector and identifies its eigenvalue as the least one. Taking the maximum over splits agrees with taking the maximum over injections. [Singular](GTZ/Singular.lean) proves the square root is the least nonnegative singular value.

## Reproduce the kernel check

From this directory, use the toolchain in [lean-toolchain](lean-toolchain) and the pinned dependencies.

```sh
lake exe cache get
lake build GTZ.Theorem
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Exchange.lean
```

The first command populates the mathlib cache. The second builds all proof modules, including the [root of the finite certificate](GTZ/Generated/Root.lean). The third checks downstream statements and guards the axiom lists of the public results. The fourth checks the alternative local proof from Section 3 and the two opening identities. Expected dependencies are `propext`, `Classical.choice` and `Quot.sound`. A complete build includes 103 certificate blocks. For limited memory, reduce the number of concurrent Lean tasks with `LEAN_NUM_THREADS`.

For the additional integer audit, byte comparison against regenerated Lean sources, legacy checks and negative controls, run [`../verify.sh`](../verify.sh). No solver, Python program or compiled search result is used as a proof rule.

To print the recorded types and dependencies without suppressing matched diagnostics, run

```sh
{ echo 'import GTZ.Theorem'; grep -E '^#(check|print axioms) ' Audit.lean; } | lake env lean --stdin
```

## Following the row exchanges in the paper

One can read [Exchange.lean](Exchange.lean) alongside Section 3. It gives a second proof of the local step. The published main theorem continues to use the rational multipliers. Both routes give the same conclusion for the same three patterns, and the permutations and transposes are handled separately in the main project.

| Step in the paper | Declaration in `GTZ.Exchange` |
| --- | --- |
| The two sums of squares in the opening example | `example_squares` |
| Complementary triples and the bound on vectors with sum zero | `columns`, `norm_identity`, `operator` |
| Total slack and distance from the reference squares | `slack_bound`, `deviation_bound`, `square_close` |
| The active squares exceed $9/25$ before assuming that they are large | `separate` |
| Control of magnitudes and cancellation in the determinant | `magnitudes`, `cofactor_identity`, `determinant` |
| Every small minor has absolute value at most $280t^2$ | `gap` |
| The same local conclusion as `GTZ.force_model` | `force_model` |

Here $t$ is the largest absolute value among the small minors. The hypothesis $t\le 1/400$ and the conclusion $t\le 280t^2$ imply $t=0$. In the formal proof the reference squares are stored in units of $1/576$. The twenty coordinates are ordered as the top minor, nine entries, the bottom minor and nine cofactors. Complementary labels differ by ten.

The six guarded axiom lists in the file cover the worked example, operator estimate, estimate on squares, separation, gap and local conclusion. The supplementary proof imports `GTZ` for its definitions and elementary identities. It uses the patterns and null-vector identities but does not apply the two tables of multiplier inequalities.

## How the calculation enters Lean

[Checker](GTZ/Checker.lean) proves `Cert.cover : Cert.Closed Cert.initial → BoxCover`. The initial domain contains every ordered candidate outside the terminal regions. The first entry has certified lower bound $37/50$, so the dyadic endpoint $47/64$ used here includes the whole range. A signed interval split checks both closed children. A score split checks both signs, imposing the two extra inequalities in the nonnegative branch. [Away](GTZ/Away.lean) excludes small total inactive mass once all scores on a support are nonpositive.

[Envelopes](GTZ/Envelopes.lean) proves the real bounds underlying the integer rows. [Facets](GTZ/Facets.lean) imposes only inequalities justified in the current branch. [Pack](GTZ/Pack.lean) proves exact cancellation at radix $2^{112}$ with a checked coefficient bound. [ReadRows](GTZ/ReadRows.lean) translates numeric data to ordinary lists. It constructs no proof. The generated terms use `decide +kernel` to check identities. [Link](GTZ/Link.lean) checks the endpoints and flags passed between modules. The public theorem consumes `GTZ.box_cover` directly.

[Certificate format and independent audit](../certificate/) · [Controls](CertificateControls.lean) · [Downstream statements](Audit.lean) · [Theorem types and 21 axiom lists](axioms.txt)

## Distinguishing the four classes

Write $d_i$ for the squared norm of row $i$. A signed permutation permutes the $d_i$, and multiplying on the right by an orthogonal matrix preserves them. The four representatives have different values of $\sum_i d_i^3$.

| Chart | Squared row lengths with multiplicities | Sum of cubes |
| --- | --- | --- |
| $A$ | three $13/18$ and three $5/18$ | $43/36$ |
| $B$ | four $11/18$ and two $5/18$ | $929/972$ |
| $B^{\mathsf T}$ | two $13/18$ and four $7/18$ | $961/972$ |
| $C$ | three $9/14$ and three $5/14$ | $183/196$ |

[Four](GTZ/Four.lean) checks the entries, orthonormality, lengths and sharpness of each representative. [Orbit](GTZ/Orbit.lean) proves the invariance and the change of orthonormal basis. [AxisPerm](GTZ/AxisPerm.lean) identifies the row and column permutations in the chart. [Classes](GTZ/Classes.lean) proves that equality selects exactly one of the four possibilities. The formal classification uses the kernel-checked linear certificate for the universal implication.

## Optional replay of the original interval traversal

[The conditional API](GTZ/Result.lean) takes `0 < GTZ.Grid.check 121`. [Soundness](GTZ/Sound.lean) proves that any successful count suffices for the ordered cover. [The unconditional API](GTZ/Theorem.lean) reaches that same cover through an independent proof. No native computation is part of the latter proof.

From this directory, with the pinned Lean toolchain, run

```sh
lake exe cache get
lake build GTZ.Classes gtzgrid
lake env lean -DwarningAsError=true Acceptance.lean
lake env lean -DwarningAsError=true Controls.lean
.lake/build/bin/gtzgrid test 12
.lake/build/bin/gtzgrid check 121
```

The first command fetches mathlib's build cache. The [small control suite](Controls.lean) runs in the kernel and checks that the three model boxes survive, both threshold conventions are respected, an inconsistent box is excluded and a one-node search is unresolved. The executable's `test 12` also visits the first twelve levels, giving 2,099 nodes. The full traversal is much more expensive. Both commands return a nonzero exit status on failure.

On macOS versions that reject the bundled linker's `__DATA_CONST` segment, relink the same two compiled objects and use the resulting executable.

```sh
leanc -Wl,-no_data_const .lake/build/ir/Replay.c.o.export .lake/build/ir/GTZ/Grid.c.o.export -o .lake/build/bin/gtzgrid-darwin
.lake/build/bin/gtzgrid-darwin test 12
.lake/build/bin/gtzgrid-darwin check 121
```

### Checkpointed interval replay

The same calculation can be checked in smaller jobs. [Frontier](GTZ/Frontier.lean) performs the first twelve levels, keeping every nonterminal child as a box with its remaining budget. [FrontierProof](GTZ/FrontierProof.lean) proves that the resulting traversal agrees with the original at **every** split depth. If all jobs return positive values, adding their counts to the number of initial nodes gives the exact total. A premature stop is retained as a zero-budget job, so it cannot pass. The conditional theorem `GTZ.gram_of_jobs` applies this result directly to the quadratic form.

```sh
lake build gtzparts
mkdir -p ../.build/jobs
.lake/build/bin/gtzparts 12 0 1 0 > ../.build/jobs/full.log
python3 compare_parts.py lean ../.build/jobs/full.log
```

On macOS, if the additional linker flag above is needed, use this command after building and run `gtzparts-darwin` in place of `gtzparts`.

```sh
leanc -Wl,-no_data_const .lake/build/ir/Parts.c.o.export .lake/build/ir/GTZ/Frontier.c.o.export .lake/build/ir/GTZ/Grid.c.o.export -o .lake/build/bin/gtzparts-darwin
```

The four arguments specify the split depth, a zero-based shard number, the number of shards and the first permitted job index. A shard processes job indices congruent to its number modulo the shard count. For parallel runs, use all shard numbers from zero through one less than the chosen count. Give each run its own file, then pass all files to `compare_parts.py lean`. Each result line records one index and its count, and the runner flushes it before continuing. An interrupted file can be kept up to its last complete line. Resume the same shard with an offset one greater than the last recorded index and a fresh file. The collector requires a complete set of indices with no duplicates and a final completion marker for each shard.

### Comparing the original interval subtrees

The [recorded counts](frontier-counts.txt) are in depth-first order, one per job. The [comparison script](compare_parts.py) can also instrument the paper's C++ code in memory. The only change to the traversal is a counter at depth 12 that prints the size of each completed subtree to standard error. The first twelve levels contain 2,099 nodes. The 1,588 subtrees below them contain another 4,906,274 nodes.

```sh
mkdir -p ../.build
python3 compare_parts.py cpp-source | c++ -std=c++17 -O3 -x c++ - -o ../.build/trace12
../.build/trace12 2> ../.build/cpp-counts.txt
python3 compare_parts.py cpp ../.build/cpp-counts.txt
```

The [native replay logs](replay-logs.tar.gz) contain six interrupted runs with 84 completed jobs and the 64 final shards with 1,504 more. Each of the 1,588 counts agreed with the C++ traversal. To compare the saved results without rerunning the search, use

```sh
mkdir -p ../.build/saved-jobs
tar -xzf replay-logs.tar.gz -C ../.build/saved-jobs
python3 compare_parts.py lean ../.build/saved-jobs/*/*.out
```

The collector reported `PASS 1588 matching subtrees, 2099 initial nodes, 4908373 nodes overall`. It rejected a missing fragment, a duplicated job and a count increased by two in separate controls. The counts are diagnostic only. The [unconditional theorem](GTZ/Theorem.lean) uses the [integer certificate](../certificate/) checked in the kernel.

## Proof map

* [Spectral](GTZ/Spectral.lean) proves a three-dimensional Cayley–Hamilton identity and a sum-of-squares certificate. With $K=5I-C^{\mathsf T}C$ and $e_2$ the second elementary coefficient, the identity is

$$
e_2(K) x^{\mathsf T} K x =
(\operatorname{tr} K-5)\|Kx\|^2 + \|CKx\|^2 + \det(K)\|x\|^2.
$$

* [Minors](GTZ/Minors.lean) derives the necessary disjunction for a split, including a singular selected block. [Normalize](GTZ/Normalize.lean) proves existence of a maximum-volume nonsingular block and the graph reduction. [Reindex](GTZ/Reindex.lean) checks the twenty labels, the order and multiplicity of all 180 single exchanges, and the score coefficients. [Routing](GTZ/Routing.lean) identifies the labelled determinants with the signed entries and cofactors of the chart.
* [Dual](GTZ/Dual.lean) proves the multiplier argument used by the main theorem. [Weights](GTZ/Weights.lean) checks 64 one-sided integer bounds and the three null-vector identities. The kernel checks the bound 11 on the change in each active square divided by $t^2$ when $t>0$. [Exchange](Exchange.lean) gives the separate counting proof in the paper.
* [Motions](GTZ/Motions.lean), [Transport](GTZ/Transport.lean), [Ordering](GTZ/Ordering.lean) and [Boxes](GTZ/Boxes.lean) justify the symmetries of the score test, the ordered box and all 28 masks. Successive maxima on a finite set of signed values handle ties.
* [Intervals](GTZ/Intervals.lean), [Ranges](GTZ/Ranges.lean), [Algebra](GTZ/Algebra.lean) and [Cuts](GTZ/Cuts.lean) prove that the executable's integer bounds enclose all feasible real points, including both signs at a square-root step. The root estimates are tested by exact squaring before use. [Sound](GTZ/Sound.lean) proves correctness by induction on the budget. A split may use any cut point because both closed children are checked.
* [Strict](GTZ/Strict.lean) shows that one nonzero cofactor from each of the three rows cannot occur on the equality supports. [Null](GTZ/Null.lean) and [Exact](GTZ/Exact.lean) prove that a zero score at a large coordinate gives equality, with all triples represented. [Axes](GTZ/Axes.lean), [Forms](GTZ/Forms.lean) and [Canonical](GTZ/Canonical.lean) recover the signed charts. The first row and second column determine the signs throughout the support.
* [Sharp](GTZ/Sharp.lean) verifies an explicit frame and exact test directions for all 120 orderings of three distinct indices. [Replay](Replay.lean) supplies the command-line interface to the search.
