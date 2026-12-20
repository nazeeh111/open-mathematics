# Verification of the direct reduction

[Statement and paper](direct-sat.pdf) · [Source](direct-sat.tex) · [Source-only archive](direct-sat.tar.gz) · [Model and related work](literature.md) · [Mixed-depth audit](mixed-depth.md)

## What the conclusion means

[Blanc, Lange, Qiao and Tan, Open Problem 1](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf) ask for an ordinary decision tree, allow adaptive membership queries and measure error on independent uniform bits. Page 2 permits a larger output tree. We take success probability at least $2/3$, include writing the output in the clock, and make no promise about the learner on unrealizable inputs.

A polynomial-time solution gives randomized search for a satisfying assignment of any satisfiable $m$-variable 3-CNF $F$ in $2^{O(m/\log m)}\operatorname{poly}(|F|)$ time. The search never returns a false witness. The negative answer to the learning question is **conditional** on [Xiaoyu Li’s Hypothesis 2.14](https://hexagonmath.org/pdf/2610.00613v2#page=11) at $C=3/4$. This hypothesis concerns SAT with length counted in literal occurrences. Neither a proof of the hypothesis nor an unconditional complexity separation is claimed.

## From a learner’s output to a certificate

1. Fix the code, random blocks and symbol table before the first query. For each test, ask whether **one common message** obeys the masks and the named clauses. Different messages for different clauses can give the wrong answer. An impossible test gives a universe element.
2. Each input to the resulting Boolean oracle is a string of independent bits for purposes of error measurement. For a query the learner may choose the entire string. Inconsistent comparisons and invalid pointer names still have a specified answer. The simulator never needs a satisfying assignment.
3. If an element has no incident row, reject before invoking the learner. One satisfying assignment would give a cover, hence nonempty incidence everywhere and a tree of at most $n$ leaves. That assignment is used only to prove the promise. On a satisfiable instance, a sufficiently accurate output within the leaf cap exposes a covering set of rows. A reachable leaf fixing $v$ distinct bits has probability $2^{-v}$ even if its path repeats tests. Contradictory paths have zero mass.
4. Equal columns within small lists force equalities along short paths. The erasure decoder expresses each original bit as a linear form in center values. A basis of the cubic clause-failure indicators prevents all candidate messages from failing. The search checks the candidates against the actual clauses.
5. On a bad draw the decoder could fail even on an exact tree. The paper charges the entire bad event. A good draw has probability at least $7/8$ for all sufficiently large inputs. Two independent learner calls on that same draw then find a witness with probability at least $(7/8)(8/9)=7/9$ on satisfiable inputs. On unsatisfiable inputs the simulation caps the run and checks every proposed assignment.

## Lean 4

The [shared Lake package](../barrier/lean/) pins Lean and mathlib 4.19.0. Four independent statements check [the functional reduction](../barrier/lean/DirectAcceptance.lean), [the adaptive reduction](../barrier/lean/AdaptiveAcceptance.lean), [the conversion from general CNF](../barrier/lean/LengthAcceptance.lean) and [the companion learning transfer](../barrier/lean/ProfileAcceptance.lean). They spell out the relevant promises and conclusions, import the proofs and are never imported by the proofs.

* [Direct.uniform_search](../barrier/lean/Direct/Uniform.lean) chooses dimensions and a correctable additive binary encoding for each sufficiently large message length, before the formula and the learner. It then handles every list of at most $(2m)^3$ three-literal clauses. The later length theorem below supplies its own conversion to triples without removing duplicates.
* [Direct.uniform_interactive](../barrier/lean/Direct/Uniform.lean) gives the implication for [adaptive query dialogues](../barrier/lean/Direct/Dialogue.lean). Each answer chooses the continuation. The transcript lemma uses agreement only at the queries actually issued. The model permits arbitrary fixed-length random tapes. A time-limited strategy can be unfolded separately on each tape. No time or correctness premise is imposed on an unsuccessful transcript. The simulation cuts off queries and substitutes a constant tree on missing or oversized returns.
* The [acceptance condition](../barrier/lean/DirectAcceptance.lean) asks for error at most $1/n$ on a balanced $n$-bit target with an exact tree of at most $n$ leaves. The bound on returned leaves is $n^{r+\lfloor\log_2(\lfloor\log_2 n\rfloor)/2^{28}\rfloor}$ for any fixed nonnegative integer $r$. In particular, any fixed polynomial is eventually included. The functional formulation caps all returns. The dialogue formulation needs only enough successful tapes within the cap.
* The [protocol](../barrier/lean/Direct/Protocol.lean) proves existence of the layouts and decoding matrices. It also proves correctness for every layout and matrix family satisfying the recipe. The matrix may depend on the row set. The proof does not supply a Boolean oracle with access to a hidden satisfying assignment.
* [Finite search](../barrier/lean/Direct/Search.lean) uses actual lists of candidates, filters by the clauses and returns an optional assignment. Every returned assignment satisfies every input clause, on **all** tapes. On satisfiable instances at least $22/27$ of joint tapes succeed under the learner premise. This is $(11/12)(8/9)$, using the formal variant’s simultaneous bound on bad draws. Enumeration of the product of the sampler and two independent learner tapes by fair bits preserves the count.

### What was constructed

| Part | Lean source |
| --- | --- |
| Binary inner code, interpolation and repair | [Inner](../barrier/lean/Direct/Inner.lean), [Grid](../barrier/lean/Direct/Grid.lean), [Directions](../barrier/lean/Direct/Directions.lean), [Repair](../barrier/lean/Direct/Repair.lean) |
| Sampling and short paths | [Counting](../barrier/lean/Direct/Counting.lean), [Table](../barrier/lean/Direct/Table.lean), [Geometry](../barrier/lean/Direct/Geometry.lean), [Separation](../barrier/lean/Direct/Separation.lean), [Draws](../barrier/lean/Direct/Draws.lean) |
| Joint tests, attainable projected words and decoding | [Feasibility](../barrier/lean/Direct/Feasibility.lean), [Clauses](../barrier/lean/Direct/Clauses.lean), [Local](../barrier/lean/Direct/Local.lean), [Universe](../barrier/lean/Direct/Universe.lean), [Finder](../barrier/lean/Direct/Finder.lean) |
| Public oracle, exact realization and leaf extraction | [Pointer](../barrier/lean/Direct/Pointer.lean), [Projection](../barrier/lean/Direct/Projection.lean), [Transfer](../barrier/lean/Direct/Transfer.lean) |
| Scales and counts | [Schedule](../barrier/lean/Direct/Schedule.lean), [Budgets](../barrier/lean/Direct/Budgets.lean), [Resources](../barrier/lean/Direct/Resources.lean), [Calibrate](../barrier/lean/Direct/Calibrate.lean) |
| Additional partition and collision lemmas | [Graphs](../barrier/lean/Direct/Graphs.lean), [Collisions](../barrier/lean/Direct/Collisions.lean) |

The formal variant uses a slightly different rounding to keep the parameters integral. It takes $b=256u$ on a grid of field degrees, $H=2^b$, and $a$ the next power of two at least $b$. It uses $N=16aH^{32}$ code positions, $k=2^{24}H^{32}$ rows in the small cover, $K=N$ for extraction, $H^5$ name bits, cluster size $H^7$, width allowance $2H^{11}$ and $n=2^{2k+1}$. The formal probabilities and resource counts apply to those choices. The paper gives another convenient parameterization. Neither proof requires an unproved erasure-code or Label Cover assumption.

The formal result includes the bound $\lfloor\log_2 n\rfloor\lfloor\log_2 m\rfloor\le C m$ with an explicit absolute constant. It bounds the sizes of several finite objects, including the table, test names, projected bit patterns and center assignments. The exponent comparison for fixed powers of $n$ uses integer logarithms. These are mathematical counts. The proof uses classical choice and does not certify a Turing-machine implementation or its bit complexity. The testing and additional representation, depth, precision and mean-depth results are paper proofs. The generic partition lemmas do not instantiate all those extensions.

### Extension from general CNF

The original paper formalized the 3-CNF endpoint. The revised verification section also records the extension to general CNF below.

* [Direct.Chain.fiber](../barrier/lean/Direct/Chain.lean) handles every general CNF with $L$ literal occurrences and names in a space of size $L$. Renumbering variables by first occurrence suffices. It produces $L+2$ triples on $2L+1$ bits. A sentinel is forced to zero, and an empty clause also requires it to be one. On each nonempty clause the first link starts a search for a true literal. Every following link passes an unsatisfied prefix to the next occurrence. The last link can only terminate with a true literal. The equivalence holds above each original assignment for every bijective numbering of the wires and triples, even at $L=0$.
* [Direct.uniform_cnf](../barrier/lean/Direct/General.lean) gives the adaptive search implication directly on these formulas. [Projection](../barrier/lean/Direct/Length.lean) sends every returned assignment to a valid original assignment and preserves the successful-tape count. The simulation uses the same $22/27$ guarantee as the 3-CNF variant.
* [Direct.uniform_rate](../barrier/lean/Direct/General.lean) handles a range of growing exponents. Write $j=\lfloor\log_2\lfloor\log_2 n\rfloor\rfloor$. For an explicit constant $C$ and every integer $d$ with $Cd^4\le j$, the output and query cap includes $n^d$. The range eventually includes every fixed $d$. The [integer comparison](../barrier/lean/Direct/Rate.lean) separately gives an exponent $w$ with $(nL)^d\le2^w$ and $w^4(\lfloor\log_2 L\rfloor+1)^3<L^4$. This last bound puts such an **aggregate** work budget below the rate in Li’s hypothesis. Proving a particular implementation runs within that budget still requires the paper’s cost argument.

The [independent input test](code/test_length.py) checks 4,678 CNFs through four literal occurrences on up to two named variables, including empty clauses, over 2,164,772 assignments to the compiled variables. It also checks a 4,096-literal clause and rejects modified boundary conditions. A fresh source review separately checked formulas with every available name through four occurrences.

### Reproduction

From the directory containing this file, with the pinned Lean toolchain and Lake available, run the following. The optional mathlib cache can accelerate a clean build. Compiling dependencies from source also works.

~~~sh
cd ../barrier/lean
lake build Barrier Direct Profile
lake env lean -DwarningAsError=true Acceptance.lean
lake env lean -DwarningAsError=true DirectAcceptance.lean
lake env lean -DwarningAsError=true AdaptiveAcceptance.lean
lake env lean -DwarningAsError=true LengthAcceptance.lean
lake env lean -DwarningAsError=true GateAcceptance.lean
lake env lean -DwarningAsError=true ProfileAcceptance.lean
lake env lean -DwarningAsError=true --run Replay.lean all
lake env lean -DwarningAsError=true --run Smoke.lean
python3 -BO reject_changes.py
~~~

[The clean Linux run](https://github.com/nazeeh111/open-mathematics/actions/runs/49495512367/job/152372401224) used the [proof sources](https://github.com/nazeeh111/open-mathematics/tree/ff933c709eefdd02dd077c78d7f9ec7a18f0d2be/problems/23-decision-tree-learning/barrier/lean) and [reproduction workflow](https://github.com/nazeeh111/open-mathematics/blob/ff933c709eefdd02dd077c78d7f9ec7a18f0d2be/.github/workflows/verify-23.yml) of the same revision. It checked 1,612 safe declarations across 62 project modules. The earlier executable checks verified 1,024 labels, six search or compatibility checks and 12 list comparisons.

The [later combined run](../log-depth/verification.md) also checked the logarithmic-depth paper’s one-batch theorem. It replayed 1,793 safe declarations in 71 modules and rejected two additional mutations. The figures in the previous paragraph refer to the earlier revision.

All seven original [negative controls](../barrier/lean/reject_changes.py) use temporary copies. Three SAT statements failed when their success numerator changed from 22 to 28. The length theorem failed upon replacing $L^4$ by $L^3$ in the strict comparison or $d^4$ by $d^3$ in the permitted range. The transfer failed with 65 in place of 47. Removing <code>Quot.sound</code> from the permitted list caused the transitive dependency check to fail as intended.

[Replay.lean](../barrier/lean/Replay.lean) reads local compiled modules as data, imports external dependencies alone at trust level zero, rejects local safe axioms and rechecks the safe declarations with Lean’s kernel. It collects their transitive axiom dependencies. The only ones found were <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>. Unsafe or partial compiler helpers are excluded from this replay. No proof uses <code>sorry</code>, an admitted lemma, a project axiom or <code>native_decide</code>. This check still trusts Lean, mathlib’s definitions and the stated translation from the mathematical problem.

## Finite and negative controls

Run the [commands in the README](README.md#reproduction) with Python 3.10 or newer. The mathematical checks have no package dependencies.

| Check | Inputs and result |
| --- | --- |
| [Mixed depth](mixed-depth.md) | Against the published quantifier and resampling convention, mean depth below $2.782$ and conditional mean above $103145$. The strict score and leaf gaps use rational bounds. |
| [Certificate replay](code/replay.py) | Five records regenerated byte for byte. The [independent verifier](code/independent.py) reconstructs their implications on 164,352 Boolean inputs and rejects separate interpolation, clause, threshold and event mutations. |
| [Joint extension](code/joint_audit.py) | 16,777,216 list and formula combinations. All 306,448 cases with no satisfying decoder candidate produce a local contradiction, including 142,359 nontrivial cases. |
| [Projected columns](code/test_columns.py) | A 257-variable example and 512 randomized differential comparisons against direct enumeration, including repeated forms |
| [Exact learning interface](code/test_interface.py) | A balanced target on $n=s=524288$ bits, 328 comparator leaves, 13,122 learner leaves, repeated tests and ignored bits. A symbolic comparison gives error exactly $1/n$ and extraction recovers a checked witness. The output here was constructed for a test. |
| [Exact expansions](code/test_signed.py) | Four small cubes, 41,472 inputs in all, and a 51-bit example where a per-graph collision estimate fails and the global bound holds |
| [Second comparison round](code/test_depth.py) | Four small cubes, 58,368 inputs in all, and all 256 mask cases in the reduced test |
| [Multiplicity](code/multiplicity.py) | Ranks 64, 435 and 435, plus $64\cdot28\cdot435$ derivative identities. A negative control checks a nonzero polynomial vanishing on all directions over the smaller field. |
| [Parameter checks](code/scales.py) | Six compressed main scales, 3,062 original and 735 retuned dimension checks. The latter check selected inequalities. At $m=2^{448}+1$ a stronger half-power estimate fails. The separate symbolic case $m=2^{2^{64}}$ checks the larger gap, recovery and width budgets together. |
| [Public witnesses](code/test_public_cover.py) | 17,408 partial-tree evaluations, 625 weighted report lists, a concentrated distribution and all 7,315 histograms in a five-point example. There were 960 histograms with a nonempty uncovered remainder. |

All large numbers in the scale checks are represented by inequalities or compressed exponents. These experiments do not construct the enormous asymptotic instances. They are controls on the proofs. The [companion study](../profile/) has separate checks for the unrestricted learning reduction and its simultaneous approximation guarantees.

## Review and contributions

Wang’s [Theorem 1.1 and Appendix B](../prior/) already imply the general uniform barrier and, by specialization, the stated 3-SAT search rate. This paper supplies a separate reduction by position sampling, repair paths and a cubic basis. The general implication carries no claim of priority.

Nazeeh Abdul-Hadi set the research question and specified the precise access, error and output model. He directed the independent check of the published mixed-depth claim, the extension of the unrestricted-target investigation, the search for existing resolutions and the requirements for formal verification and publication.

The project already contained the gap-CSP proof and a local draft of the direct SAT reduction with initial code and Lean files. Codex recovered and audited that draft, developed the simultaneous expansion and depth constructions, extended the precision argument, completed the finite formal reduction, wrote the checks and prepared the manuscripts. Separate fresh-context AI reviews examined the pinned proofs. They tested the same-message requirement, the bad-draw quantifiers, collision accounting and the range of the public approximation algorithm. The latter runs in polynomial time at the reduction’s padded dimension. A family of independent singleton pointers shows why the raw dimension would not suffice in general.

A further formal review flagged the empty-incidence case. For example, select the two clauses $x\lor x\lor x$ and $\neg x\lor\neg x\lor\neg x$ with no blocks. That impossible test has no incident row. Ignoring the rejection rule would turn its success condition into an empty conjunction, making the balanced oracle trivial. The paper rejects such inputs, and the formal extraction uses satisfiability. The review also motivated the separate adaptive statement and transitive axiom check above.

The research record credits the underlying work of the cited authors. The manuscripts have not undergone external peer review. Neither the source review nor the public search establishes priority.
