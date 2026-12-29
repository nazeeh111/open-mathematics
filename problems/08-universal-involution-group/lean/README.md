# Lean 4 proof of the four-generator results

[Result.lean](Result.lean) proves the exact order $2^{268}$, nilpotency class ten and the ten elementary abelian lower central dimensions $4,6,8,18,24,44,60,60,32,12$. The proof requires no hypothesis on a numerical calculation, auxiliary model or pair law beyond the definition of the group.

| Theorem in `UniversalInvolutionGroup` | What it gives |
| --- | --- |
| `kourovka_20_50` | A duplicate-free list of length $2^{268}$ containing every element, the lower central series result, and the equalities $Z_{10}=G_4$, $Z_9\ne G_4$. |
| `four_involution_order` | Four distinct generators of order two in the universal group, a unique normal index in `Fin (2^268)` for each element, and a duplicate-free list of length at most $2^{268}$ covering any generated target. |
| `largest_four` | A covering list of length $2^{268}$ for any generated model with four square-one marks. This list can have repetitions. |

The downstream theorems in [Acceptance.lean](Acceptance.lean) apply the results with the original hypotheses. `Acceptance.attained` gives both the law and the exact cardinality. `Acceptance.every_target` proves the bound and the unique marked surjection for every generated group. `Acceptance.dimensions` expands all ten factors and the two class conditions. `Acceptance.pair_law` tests the universal quantifiers of the law in the constructed model.

The formal group is `UniversalInvolutionGroup.G4`, an abbreviation for `Universal 4` in [Universal.lean](Universal.lean). The underlying terms contain the identity, arbitrary products, inverses and four marks. Its congruence includes the conditional fourth-power relation for arbitrary terms whose squares are equal to the identity. Quotient exactness proves that every square-one pair in the quotient satisfies the law. The lift into any marked admissible group is the unique homomorphism sending marks to the specified elements, and is surjective for generated targets.

[FourInvolutions.lean](FourInvolutions.lean) gives an equivalent statement using elements of **order exactly two**. `GroupLaws.pairLaw_iff` proves that even the law restricted to distinct involutions implies the square-one version. Generation in this formulation means every subgroup containing the four specified elements is the whole group. `four_witness` checks this property and the four distinct nonidentity generators in the universal group. `universal_four` gives the unique marking-preserving surjection onto each generated target, in any universe.

## The same statement in mathlib

[The optional client](../mathlib/MathlibCheck.lean) formulates the order theorem for `Group` and `Nat.card`. The conclusion includes a finite witness with four distinct generators and a unique surjection preserving the generators onto every qualifying target. The target group is arbitrary. Its finiteness follows from the surjection, before any comparison of cardinalities. Follow the [client instructions](../mathlib/README.md) after running the main verification.

## Build and replay

Use Lean 4.19.0 and Python 3.10 or newer. The only required libraries come with Lean and Python. From this directory run

```sh
python3 -B verify.py
```

The default stage is `complete`. It compiles all local proof dependencies and requires the kernel audit to pass on 44 named results. This is a substantial computation. For a quick integrity check, `python3 -B verify.py --check-sources` compares the source closure against [sources.sha256](sources.sha256) without running Lean.

To check one part, append `--stage NAME` to the build command. Each invocation starts in an empty directory.

| Stage | Last module | Scope |
| --- | --- | --- |
| `ordinary` | [FinitenessAudit](FinitenessAudit.lean) | Finiteness, nilpotence and a common power-of-two exponent before introducing the table. |
| `bridge` | [PCEndpoint](PCEndpoint.lean) | The implication from the four conditions below. |
| `bound` | [PCBound](PCBound.lean) | Numbering, rank, relations, order at most $2^{268}$ and class at most ten. |
| `coordinates` | [PCOutcome](PCOutcome.lean) | The upper bound and existence of a group with all $2^{268}$ normal forms. This stage leaves the pair law open. |
| `power` | [PowerResult](PowerResult.lean) | The pair law for every coordinate model of the table, plus both truncation controls. |
| `complete` | [Acceptance](Acceptance.lean) | The full comparison, downstream statements and the preceding checks. |

[verify.py](verify.py) uses `LEAN` if set, otherwise `lean`. It sets one worker, treats warnings as errors and records source and object hashes in a fresh directory under `.lake` or a directory supplied to `--output-parent`. The verifier checks the hashes again around replay and retains the transcript as `replay.txt`. An interrupted run has no final pass marker.

[ReplaySelected.lean](ReplaySelected.lean) traces the logical dependencies of the named results, including proof bodies, inductive declarations and constructors. It imports `Std` into a fresh environment, then checks the missing declarations with Lean’s kernel and compares the results with their imported versions. The test uses actual membership in that environment, including for dependencies from `Init`. After each module the checker retains the checked kernel environment and starts a new elaborator index. This keeps private helper names from distinct modules separate. Axiom audits before and after replay allow only `propext`, `Classical.choice` and `Quot.sound`. [The release transcript](verification.txt) records the checked theorem names, dependencies and input versions.

### Repeating the release check

Run `python3 -B verify.py --separate-replay` to divide the kernel check into 38 sessions and a closing comparison. This command and the default command both compile every module from source in a new directory. The default checks the entire proof in one kernel environment over `Std`.

1. The [19 presentation sessions](pc-session.json) cover 11 results on the ordinary group, 33 ranges of equations, 16 ranges of overlap checks and the numbering proof.
2. The [19 power sessions](power-session.json) cover 35 results. Nine of the sessions verify consecutive intervals of the commutator calculation. The others check the square of the proposed commutator, the two-input polynomial identity, the one-input square data, 15 sets of relations and eight additional cases.
3. The [driver](replay_stages.py) checks each successful exit and reads the complete transcript. It compares source and compiled file hashes for every input. The published records document earlier executions. The command uses only the successful checks made during its own run.
4. The [closing program](ReplayJoined.lean) traces the 63 groups of dependencies and checks all shared declarations for agreement. Each retained declaration must depend only on other retained declarations or on `Std`. Lean checks the remaining proofs in the kernel, including the composition of the nine intervals. It audits all 44 final results. The closing program alone cannot verify the proof. It relies on the driver's observations of the earlier kernel runs.

The [standard-library check](../library-check/README.md) replays the 2,800 dependencies already present in the starting environment, beginning with an empty kernel environment. Keep the directory printed after `Clean build` for this step or for the mathlib check.

## From the universal object to the numerical question

| Stage | Main declarations and files |
| --- | --- |
| Ordinary commutators | The [orbit construction](ElementaryOrbit.lean), [polarization](OrbitPolarization.lean), [tree identities](TreeRules.lean) and [four-input identities](GuardRules.lean) prove all local substitutions. |
| Hypercentrality | [BaseTail](BaseTail.lean), [IntermediateTail](IntermediateTail.lean) and [MarkedTail](MarkedTail.lean) are explicit straight-line proofs. [OrdinarySeed](OrdinarySeed.lean) specializes the conclusion to the canonical marks. |
| Collapse | [ComplementCoverage](ComplementCoverage.lean), [MarkedBlocks](MarkedBlocks.lean) and [ColourDescent](ColourDescent.lean) show the quotient by the union of the finite upper central terms is trivial. [FinitenessAudit](FinitenessAudit.lean) applies the resulting theorems. |
| Normal forms | [PCSpec](PCSpec.lean) defines the meaning of ordered coordinates and the property `Admissible`. [PCTable](PCTable.lean) checks every parent and weight. [PCCoordinates](PCCoordinates.lean) constructs groups on successive suffixes via split extensions. |
| Collection | [PCMask](PCMask.lean) and [PCFirst](PCFirst.lean) prove the bit operations used by [PCCross](PCCross.lean) and [PCCollect](PCCollect.lean). The invariant [Adjust](PCErrors.lean) retains a genuine central element accounting for every discrepancy. The collector returns `none` on an exhausted bound. |
| Consistency | [PCOverlap](PCOverlap.lean) proves that successful critical tests preserve both the relations and the involution property of each extension automorphism. [PCHeavy](PCHeavy.lean) handles all triples above total weight ten. |
| Upper bound | [PCEqOverlap](PCEqOverlap.lean) and [PCNecessary](PCNecessary.lean) turn the same tests and specific fourth powers into necessary linear equations. [PCRank](PCRank.lean) proves the descending and ascending pivot inductions, then [PCUpper](PCUpper.lean) gives all ordinary interchanges. |
| Actual cardinality and class | [PCOrder](PCOrder.lean) uses a list without repetition covering every ordinary element. [PCLayers](PCLayers.lean) defines the lower central series with index zero for the full group. [PCCosets](PCCosets.lean) exhibits complete, nonredundant coset systems of sizes $2^d$, proves each factor has exponent two and is abelian, and finds a nonidentity word of weight ten. |

## Four checks required by the comparison

* **Numbering** assigns each nondefining pair of weight sum at most eleven to a distinct slot. The [column checker](PCColumns.lean) verifies the inverse addresses. Empty addresses must be justified by weight or the exact defining bracket.
* **Equations** are the [7,754 selected comparisons](pc-rows.txt). [PCQuery](PCQuery.lean) checks the overlap orientation and every orbit substitution. [PCCheck](PCCheck.lean) compares the actual error vector to the claimed triangular combination at each slot. Decoding forces a pivot’s leading bit and permits only smaller bits below it. Only strictly higher pivots can participate in a combination.
* **Coverage** requires every relevant critical triple of total weight at most ten to succeed. A reference into the equation list is accepted only if it names the very same input triple, as shown in [PCCertified](PCCertified.lean).
* **Admissibility** is a separate universal statement about every pair of square-one elements in a coordinate model. [PowerFunctions](PowerFunctions.lean) relates the fourth power to the square of the commutator, and [PowerWeight](PowerWeight.lean) proves the weighted-degree bound for the coordinate functions.

The [equation checks](PCEquationChecks.lean) combine 33 separately compiled modules, and the [overlap checks](PCCoverChecks.lean) combine 16 more. The numbers in [PCChecks](PCChecks) are the first slots of half-open intervals. Every interval has an explicit proposition of the form `PassRange test low high`. The joining lemma checks the common endpoint. The final propositions cover every slot in `[0,7754)` for the selected rows and every last-letter index in `[0,224)` for consistency. A larger index has weight at least nine, so a triple containing it has weight at least eleven.

In the batched commutator calculation, [PowerTrim](PowerTrim.lean) proves that short collection computes exactly the first 224 coordinates of full collection. These are the layers through weight eight. A commutator has no bits of weight one. The omitted factors of weight nine or ten therefore commute with the whole word and square to the identity. [PowerTrimSquare](PowerTrimSquare.lean) proves that the square is unchanged. The [control theorems](PowerControls.lean) `PC.Power.Batch.mark_test` and `PC.Power.Batch.eighth_test` show why this argument needs the vanishing first layer and why it must keep the whole eighth layer. Both statements and their nonidentity conclusions use the same table.

[PowerEarly](PowerEarly.lean) shortens the collection through weight eight. A letter of weight at least six never serves as a pivot. Once its weight plus that of the current pivot reaches nine, none of the remaining pivots can create a retained correction with it. The checker includes its exponent in the final parity sum for that letter. The theorem `Early.correct` identifies the resulting word with the original short collection.

### Why the commutator calculation can be split

[PowerCut](PowerCut.lean) keeps three things at a break in collection. They are the exponents already fixed, the remaining word in its exact order, and a parity for each kind of letter moved aside. The theorem `Pivot.agree` shows that equal data give the same final word. `Pivot.resume` proves that a checked transition can be followed by any remaining sequence of passes. A term elaborator proposes intermediate values. A wrong value would fail the equality check.

The nine runs cover all 60 passes in order. The filenames use zero-based indices. For example, [PowerStepAt06](PowerStepAt06.lean) starts after six passes and checks the next two. [PowerStepAt00](PowerStepAt00.lean) starts from the commutator on the full grid. [PowerStepAt36](PowerStepAt36.lean) finishes the computation and compares its result to the proposed word through weight eight. The theorem `comm_checked` in [PowerCommutator](PowerCommutator.lean) joins these equalities. [PowerPairSquare](PowerPairSquare.lean) then uses both `no_marks` and `comm_checked` to prove the full identity for the square.

## Why the pair check covers every involution

1. [PowerFirst](PowerFirst.lean) proves from the square of an unrestricted word that at most one mark occurs in a square-one word. [PowerInterpolation](PowerInterpolation.lean) works on the larger family of bit vectors obeying this restriction, which is closed under removing bits. It needs no closure assumption about the square-one elements themselves.
2. [PowerSmall](PowerSmall.lean) checks each needed bit of the one-input squares. [PowerCompletion](PowerCompletion.lean) keeps the exact ordered expressions for the remaining bits. [PowerUnary](PowerUnary.lean) verifies 1,870 identities coming from squares and eight further relations by cases.
3. [PowerMiddleSquare](PowerMiddleSquare.lean) checks all 268 coordinates of the square of the proposed commutator. [PowerPairSquare](PowerPairSquare.lean) identifies them with the square of $X^{-1}Y^{-1}XY$ on the two-input grid. Using $(XY)^2$ in place of this commutator before imposing the square-one hypotheses would invalidate the test.
4. [PowerLaw](PowerLaw.lean) supplies a polynomial identity for each output. With indices starting at zero, outputs 0–103 use direct expansion. [Output 224](PowerCoefficient224.lean) uses grouping, and outputs 104–223 and 225–267 combine grouping with table lookups. [PowerGrouped](PowerGrouped.lean) and [PowerMemo](PowerMemo.lean) prove that grouping repeated terms and using the [512 checked entries](PowerVerifiedSheets.lean) still supply witnesses for the original degree and grid tests. [PowerTensor](PowerTensor.lean) extends each identity to arbitrary compatible inputs by interpolation. At a pair of square-one inputs every summand vanishes, and only then is the commutator square identified with the fourth power of the product.
5. [PowerResult](PowerResult.lean) proves `PC.table_admissible`. [Result](Result.lean) applies `PC.comparison` to this proof, discharging the last premise of the comparison.

For exact numerical data and controls, see the [verification record](../verification.md). [make_pc_data.py](make_pc_data.py) emits the table, and [make_pc_checks.py](make_pc_checks.py) reconstructs both the equations and the rank witness. Its default mode checks byte agreement without editing the files. The proof itself directly inspects the constants in [PCData](PCData.lean), [PCNumbers](PCNumbers.lean) and [PCElimination](PCElimination.lean).

## Earlier calculations

The following files are supplementary to the proof above and keep their original verification boundaries.

[The rank-three and balanced-interchange certificate](../rank-three-certificate.md) proves that the universal three-mark group has exactly 2,048 elements. It also verifies the two central words vanish together in the universal four-mark group. Run `./verify_rank_three.sh` here to build these proofs and audit their axiom dependencies. This supplementary certificate does not determine the rank-four order.

Run Lean 4.19.0 from this directory.

```sh
lean -o Universal.olean Universal.lean
LEAN_PATH=. lean -o Residual.olean Residual.lean
LEAN_PATH=. lean -o PartialConjugation.olean PartialConjugation.lean
lean -o GapKernel.olean GapKernel.lean
LEAN_PATH=. lean -o Ramsey.olean Ramsey.lean
LEAN_PATH=. lean -o MarkedCenter.olean MarkedCenter.lean
LEAN_PATH=. lean -o OrbitProduct.olean OrbitProduct.lean
LEAN_PATH=. lean -o TripleProduct.olean TripleProduct.lean
LEAN_PATH=. lean -o PerfectCentralizer.olean PerfectCentralizer.lean
LEAN_PATH=. lean -o AdjacentCentralizer.olean AdjacentCentralizer.lean
LEAN_PATH=. lean -o DihedralOrbit.olean DihedralOrbit.lean
LEAN_PATH=. lean Verify.lean
```

The importing module also proves that every iterated left-normed commutator of the marking has square one. The square-one theorems use no axioms. It also checks that the commutator of two square-one inputs is symmetric and commutes with its last input, using only `propext`. The other printed dependencies are confined to Lean’s standard `propext` and `Quot.sound`. The quotient orders and the residual criterion are proved in the accompanying mathematical notes and Python calculations.

`Residual.lean` defines the recursively nested residual word using a list of
arbitrary conjugators and proves that each value at a marked generator is
square-one. In an abstract group, if all one-step extensions of a word value
vanish, then any two elements of the normal closure of that value commute.
The closure includes conjugates, products and inverses, and the file verifies
its stability under conjugation. This step uses the group laws alone, so it
applies in the quotients used in the residual argument.

`PartialConjugation.lean` uses the universal lifting property to conjugate any
subset of the marks by one fixed, untouched mark. The lift preserves the
group operations and its composite with itself is the identity. The
single-mark specialization is the automorphism used in the finite-index
argument.


`GapKernel.lean` checks the finite linear calculation on the packed
coordinates printed by `residual_module_action.g`. The projected permutation
actions generate 95 by XOR from every nonzero projected vector. The second
partial conjugation has difference 2048 on every lift of 95, and the
marked permutations of 2048 contain all twelve top basis vectors. The
combined theorem works for an arbitrary predicate closed under XOR and the
three specified actions. Lean verifies the numeric inference. The
identification of the coordinates and maps with the group-theoretic kernel
comes from the GAP calculation.

The group-law lemmas in `Residual.lean` also verify the fourth-power
comparison used in the same-parity calculation. For square-one inputs,
the fourth power of their product is the square of their commutator.
If a second square is the first square times a commuting square-one
tail, the fourth powers agree. The paired version states these
hypotheses directly for two commutators of square-one inputs.


`Residual.lean` verifies that conjugating one square-one element by two
commuting square-one elements gives a commuting pair. `Ramsey.lean`
checks the four-vertex collection under explicit common-commutator
hypotheses. The four-fold product is square-one, has the common
commutator with each inside vertex, and commutes with any outside
element that has the same commutator with all four vertices.

`MarkedCenter.lean` verifies the marking test used when passing up the upper central series. In any surjective group image of the universal group, an element whose commutator with every marking image is trivial commutes with every element. This allows application to quotients even if the pair law has not been proved there. The six-equation computation and the numerical finite-image order are outside this formalization.

`OrbitProduct.lean` verifies the four-conjugate expansion of the first obstruction in an arbitrary group with a square-one middle input. In the application the conjugates commute, so their product is independent of ordering. The file also verifies the commutator rewrite used to locate the right factor’s defect in the fourteenth lower central term of a marked completion. GAP supplies the local pairing table.

`TripleProduct.lean` proves the three-square-one-element implication used in the order-four subgroup test.

`PerfectCentralizer.lean` proves that a normal perfect subgroup centralizes every finite upper central term, by induction directly from the group laws. This supplies the converse implication in the finite-orbit test.

The same module verifies that an element of the second upper central term commutes with every commutator, the group-law step in the central extension obstruction.

`AdjacentCentralizer.lean` verifies the commuting rows used in the adjacent-pair calculation. For square-one $t,x,z,d$ with $t$ commuting with $x,z$, the commutator $[d,t]$ centralizes $[d,x]$, $[d,z]$, their commutator, and $[d,[x,z]]$. It also checks the graded Jacobi calculation in an abstract characteristic-two bracket algebra. Relating that algebra to the lower central series and establishing class five remain mathematical steps. A separate GAP check (not by a third party) verifies the full adjacent implication and the marked descent.

`DihedralOrbit.lean` verifies the two finite dihedral-module quotients, the norm identities, and fourth and eighth powers by direct finite computation. The accompanying mathematical argument identifies these coordinates with sections of the genuine marked subgroup. The corrected-mark automorphism also has a separate Lean proof in `BalancedSwapVerified.lean`.
