# Lean 4 verification

This project accompanies [Selecting three rows from six in a real isometry](../paper.pdf). It uses Lean 4 and mathlib v4.19.0. The [manifest](lake-manifest.json) pins mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

## Reading the theorem

[Least](GTZ/Least.lean) proves that `leastGram` is the attained least eigenvalue of the three-row Gram matrix and `m` is its maximum over all injective selections. The equivalences `le_m_iff`, `lt_m_iff`, `m_eq_iff` and `leastGram_eq_iff` connect those extrema to the propositions below.

[Checker](GTZ/Checker.lean) offers a second way to prove `BoxCover`. It verifies integer combinations of linear inequalities. [CertificateControls](CertificateControls.lean) checks a nonempty subinterval and rejects an incomplete tree, a certificate applied to the wrong domain and a radix carry. These checks do not establish `BoxCover` on the entire domain. [Format and trust boundary](../certificate/)

```sh
lake build GTZ.Least GTZ.Checker GTZ.Link GTZ.ReadRows
lake env lean -DwarningAsError=true CertificateControls.lean
```

## What is checked

The [row selection theorems](GTZ/Result.lean) and the [classification theorem](GTZ/Classes.lean) reduce the unrestricted bound, strictness for six distinct row directions and the four equality classes to one closed arithmetic statement.

```lean
0 < GTZ.Grid.check 121
```

Here `check` calls the [integer search](GTZ/Grid.lean) on its initial box. Zero indicates an unresolved search. A successful execution returns the number of nodes visited. The proof of [soundness](GTZ/Sound.lean) applies to every recursion budget. It uses no assumptions about the compiled program, running time, node count, or input matrix beyond the explicitly stated hypotheses.

The kernel checks the implication. Evaluating the full search is a separate computation. No result from native compilation has been imported as a theorem. The project uses no admissions or additional axioms. The top-level implications have only `propext`, `Classical.choice` and `Quot.sound` as axiom dependencies.

| Theorem | Statement | Extra computational hypothesis |
| --- | --- | --- |
| `GTZ.gram_nonnegative` | An injection $f$ of three row indices gives $x^{\mathsf T}(6U_f^{\mathsf T}U_f-I)x\ge 0$ for all real $x$. | Positive count |
| `GTZ.strict_selection` | If no row is a scalar multiple of any other, a single injection gives strict inequality for every $x\ne0$. | Positive count |
| `GTZ.equality_charts` | Absence of a strictly good triple is equivalent to one of the signed graph forms, allowing row and column permutations and transposition. | Positive count |
| `GTZ.equality_iff_unique` | Equality holds precisely on the four distinct orbits under signed row permutations and right orthogonal multiplication. | Positive count |
| `GTZ.Family.occurs` and `GTZ.orbit_sharp` | All four classes occur. Every frame in any of the four orbits is sharp. | None |
| `GTZ.equality_everywhere` | If no triple is strictly good, every nonsingular triple satisfies the bound and has a nonzero equality vector. | Positive count |
| `GTZ.classified_are_tight` | Every nonsingular triple of a frame on the list is sharp. | None |
| `GTZ.Sharp.exact_example` | A concrete orthonormal frame satisfies the bound and has no strictly good triple. | None |

A split is a bijection from two copies of three labels to six labels. The first copy selects three different rows and the second orders their complement. The [downstream checks](Acceptance.lean) expand the arithmetic hypothesis and use fresh statements with an injection and explicit coordinate sums. They also check axiom dependencies. Both the quadratic-form and eigenvalue formulations are available. Lean works directly with signed permutations of row labels and orthogonal three-by-three matrices.

## Distinguishing the four classes

Write $d_i$ for the squared norm of row $i$. A signed permutation permutes the $d_i$, and multiplying on the right by an orthogonal matrix preserves them. The four representatives have different values of $\sum_i d_i^3$.

| Chart | Squared row lengths with multiplicities | Sum of cubes |
| --- | --- | --- |
| $A$ | three $13/18$ and three $5/18$ | $43/36$ |
| $B$ | four $11/18$ and two $5/18$ | $929/972$ |
| $B^{\mathsf T}$ | two $13/18$ and four $7/18$ | $961/972$ |
| $C$ | three $9/14$ and three $5/14$ | $183/196$ |

[Four](GTZ/Four.lean) checks the entries, orthonormality, lengths and sharpness of each representative. [Orbit](GTZ/Orbit.lean) proves the invariance and the change of orthonormal basis. [AxisPerm](GTZ/AxisPerm.lean) identifies the row and column permutations in the chart. [Classes](GTZ/Classes.lean) proves that equality selects exactly one of the four possibilities. All of these calculations except the universal coverage implication are independent of the large box traversal.

## Reproduction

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

## Checkpointed replay

The same calculation can be checked in smaller jobs. [Frontier](GTZ/Frontier.lean) performs the first twelve levels, keeping every nonterminal child as a box with its remaining budget. [FrontierProof](GTZ/FrontierProof.lean) proves that the resulting traversal agrees with the original at **every** split depth. If all jobs return positive values, adding their counts to the number of initial nodes gives the exact total. A premature stop is retained as a zero-budget job, so it cannot pass. The theorem `GTZ.gram_of_jobs` applies this result directly to the quadratic form.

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

### Comparison by subtree

The [recorded counts](frontier-counts.txt) are in depth-first order, one per job. The [comparison script](compare_parts.py) can also instrument the paper's C++ code in memory. The only change to the traversal is a counter at depth 12 that prints the size of each completed subtree to standard error. The first twelve levels contain 2,099 nodes. The 1,588 subtrees below them contain another 4,906,274 nodes.

```sh
mkdir -p ../.build
python3 compare_parts.py cpp-source | c++ -std=c++17 -O3 -x c++ - -o ../.build/trace12
../.build/trace12 2> ../.build/cpp-counts.txt
python3 compare_parts.py cpp ../.build/cpp-counts.txt
```

The counts serve as reproducibility checks. Neither the target total nor this text file is used by Lean to decide which boxes to discard or accept.

## Proof map

* [Spectral](GTZ/Spectral.lean) proves a three-dimensional Cayley–Hamilton identity and a sum-of-squares certificate. With $K=5I-C^{\mathsf T}C$ and $e_2$ the second elementary coefficient, the identity is

$$
e_2(K) x^{\mathsf T} K x =
(\operatorname{tr} K-5)\|Kx\|^2 + \|CKx\|^2 + \det(K)\|x\|^2.
$$

* [Minors](GTZ/Minors.lean) derives the necessary disjunction for a split, including a singular selected block. [Normalize](GTZ/Normalize.lean) proves existence of a maximum-volume nonsingular block and the graph reduction. [Reindex](GTZ/Reindex.lean) checks the twenty labels, the order and multiplicity of all 180 single exchanges, and the score coefficients. [Routing](GTZ/Routing.lean) identifies the labelled determinants with the signed entries and cofactors of the chart.
* [Dual](GTZ/Dual.lean) proves the multiplier argument. [Weights](GTZ/Weights.lean) checks all 64 one-sided integer certificates for Lemma 3.1 and the three null-vector identities. The kernel checks the threshold 11 needed in the proof. The sharper costs in the paper are reproduced by [local.py](../local.py). [Rigidity](GTZ/Rigidity.lean), [Local](GTZ/Local.lean) and [GTZ](GTZ.lean) prove that every small coordinate vanishes. Two off-diagonal row identities replace the two-small-entry subcase in the paper.
* [Motions](GTZ/Motions.lean), [Transport](GTZ/Transport.lean), [Ordering](GTZ/Ordering.lean) and [Boxes](GTZ/Boxes.lean) justify the symmetries of the score test, the ordered box and all 28 masks. Successive maxima on a finite set of signed values handle ties.
* [Intervals](GTZ/Intervals.lean), [Ranges](GTZ/Ranges.lean), [Algebra](GTZ/Algebra.lean) and [Cuts](GTZ/Cuts.lean) prove that the executable's integer bounds enclose all feasible real points, including both signs at a square-root step. The root estimates are tested by exact squaring before use. [Sound](GTZ/Sound.lean) proves correctness by induction on the budget. A split may use any cut point because both closed children are checked.
* [Strict](GTZ/Strict.lean) shows that one nonzero cofactor from each of the three rows cannot occur on the equality supports. [Null](GTZ/Null.lean) and [Exact](GTZ/Exact.lean) prove that a zero score at a large coordinate gives equality, with all triples represented. [Axes](GTZ/Axes.lean), [Forms](GTZ/Forms.lean) and [Canonical](GTZ/Canonical.lean) recover the signed charts. The first row and second column determine the signs throughout the support.
* [Sharp](GTZ/Sharp.lean) verifies an explicit frame and exact test directions for all 120 orderings of three distinct indices. [Replay](Replay.lean) supplies the command-line interface to the search.
