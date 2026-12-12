# Lean 4 verification

This project accompanies [Selecting three rows from six in a real isometry](../paper.pdf). It uses Lean 4 and mathlib v4.19.0. The [manifest](lake-manifest.json) pins mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

## What is checked

The [top-level results](GTZ/Result.lean) reduce the unrestricted theorem, strictness for six distinct row directions and the equality description in graph coordinates to one closed arithmetic statement.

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
| `GTZ.equality_everywhere` | If no triple is strictly good, every nonsingular triple satisfies the bound and has a nonzero equality vector. | Positive count |
| `GTZ.classified_are_tight` | Every nonsingular triple of a frame on the list is sharp. | None |
| `GTZ.Sharp.exact_example` | A concrete orthonormal frame satisfies the bound and has no strictly good triple. | None |

A split is a bijection from two copies of three labels to six labels. The first copy selects three different rows and the second orders their complement. The [downstream checks](Acceptance.lean) expand the arithmetic hypothesis and use fresh statements with an injection and explicit coordinate sums. They also check axiom dependencies. The formal statements use quadratic forms. The paper gives the corresponding eigenvalue formulation, identifies normalized graphs up to right orthogonal factors, and counts the four inequivalent classes.

## Reproduction

From this directory, with the pinned Lean toolchain, run

```sh
lake exe cache get
lake build GTZ.Result gtzgrid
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
