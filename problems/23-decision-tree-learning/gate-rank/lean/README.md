# Lean 4 results

This standalone Lean 4.19.0 project fixes mathlib at [c44e0c8e](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) in its [manifest](lake-manifest.json). With the pinned toolchain and Python 3.10 or later, run in this directory

```sh
lake exe cache get
lake build Monotone
lake env python3 -B check.py
```

The first step is optional with a matching populated dependency cache. The recorded local check used cached dependencies. [Acceptance.lean](Acceptance.lean) imports [Monotone.lean](Monotone.lean), requests particular dependent types and prints representative axiom lists. [check.py](check.py) runs this consumer with warnings treated as errors. It also alters one conclusion in each consumer in memory and requires the corresponding type errors. This checks sensitivity to the requested statement. It does not establish that every stronger numerical constant is false.

[Replay.lean](Replay.lean) reads the built project modules from the import root. It loads the external imports with zero trust level and replays the safe project declarations in dependency order. It rejects duplicates, preloaded project modules, missing expected names, new project axioms and unapproved transitive axioms. Runtime helpers marked unsafe or partial are excluded. A control removes `Quot.sound` from the allowlist and requires an axiom rejection.

**Recorded check.** 746 named public statements among 2,585 safe declarations from 130 modules, including the root. There were 1,503 excluded unsafe or partial compiler declarations. All 297 consumer changes and the altered axiom list were rejected. The transitive axiom set was `Classical.choice`, `propext` and `Quot.sound`. No proof placeholders, native evaluation axioms or new axioms are used.

## Learning an interrupted scan

The [paper](../frequency.pdf) adds 37 named statements with matching consumers. The rational inequalities are finite versions of the mass comparisons in the paper.

| File | Checked steps |
| --- | --- |
| [RankBudget](Monotone/RankBudget.lean) | Monotone corner tests, order separation, subset counts, full branch copies and the $8^B$ recurrence. |
| [Proposal](Monotone/Proposal.lean) | Weighted error on a partition, choosing by estimates, the loss from duplicating child searches and the $32^B$ bound. |
| [ScanCalibration](Monotone/ScanCalibration.lean) | Ordered responses with common backgrounds, strict order from separated totals, the midpoint witness, comparison of two score contributions and the final depth charge given the predictor inequalities. |
| [WeightedIncidence](Monotone/WeightedIncidence.lean) | Weight monotonicity, a weighted comparison from a supplied injection and a stronger auxiliary single-slot comparison for shadow counts. |
| [Frequency](Monotone/Frequency.lean) | Degree averaging, composition factors, score separation and finite tail and frontier inequalities. The moment bounds are auxiliary checks. |

The probability estimates for learning the partition, coefficient formulas, stopping argument, resampling and connection of these inequalities to an entire algorithm use the written proofs. Lean does not verify the Python programs or the complete asymptotic theorem.

## Scope of the formal results

| Part | What the proofs establish |
| --- | --- |
| [Rank](Monotone/Rank.lean) and [uniform inputs](Monotone/Uniform.lean) | Ordinary binary trees, leaf counts, rank recurrence, substitution, adaptive path volumes and truncation. `Tree.compile` bounds all erroneous assignments when short paths are correct. |
| [Extreme inputs](Monotone/Extremes.lean) and [lifts](Monotone/Lifts.lean) | Leaf addresses, injection of extreme points and favorable supports at restricted extremes. `Tree.excess` bounds the sum of the global extreme count and the number of nonglobal extremes on a face whose pins the tree actually probes. Both labels are counted together. |
| [Exceptional leaves](Monotone/Exceptional.lean), [rank search](Monotone/RankSearch.lean) and [terminals](Monotone/Terminals.lean) | A tree with few positive leaves admits a rank-bounded equivalent after pruning. `RankSearch.solve` searches an ordered variable list, commits to a successful lower-rank side and can fail. `infeasible` and `sound` prove its two directions. `RankSearch.terminal` combines them with the uniform bound. |
| [Section comparison](Monotone/Closure.lean), [reachability](Monotone/Reach.lean) and [contraction](Monotone/Contract.lean) | Forced coordinates from unequal active sections, sink selection, row tests, agreement or a refinement step. |
| [Count grid](Monotone/Grid.lean) and [product bound](Monotone/ProductGrid.lean) | An uncovered vector of bounded interior product from the two pattern budgets. The integer argument uses tensor powers. [Swap](Monotone/Swap.lean) covers the exceptional-slot variant. |
| [Shrinking](Monotone/Shrink.lean), [verification](Monotone/Verify.lean) and [learning loop](Monotone/Learn.lean) | Minimization to an extremal disagreement, verification by capped lists, progress and exact termination for a supplied consistent builder. |
| [Weighted rank](Monotone/Weighted.lean), [projection](Monotone/Simulation.lean) and [terminal costs](Monotone/Color.lean) | Restriction, simulation of interleaved probes on disjoint blocks, the weighted lower bound and a one-sided rank increase. |
| [Assembly](Monotone/Assembly.lean) and [final bounds](Monotone/Guarantee.lean) | Rank bookkeeping for the permitted cases, the factor seven, and conversion of dyadic horizons to an ordinary size and error bound. |
| [Activation](Monotone/Activation.lean) and [interleaving](Monotone/Interleave.lean) | Finite counting inequalities for the greedy lower bound and a product estimate for an adaptive protocol with given local potential inequalities. |
| [Joint queries](Monotone/Joint.lean) and [plans](Monotone/Reset.lean) | Counting by leaf address and a word encoding the designated set. Separate minima, monotonicity and the incidence sum. A true-cost plan with arbitrary child predictors gives a fresh ordinary tree at no extra leaf cost. There is a bound on the charge of a comparison plan. |
| [Monomial subsets](Monotone/Shadow.lean) | A downward-closed basis by slicing, upper sums for an integer coefficient table, the support product bound and the identity for complementing all coordinates. |
| [Ten-bit gate](Monotone/Ten.lean), [conditional moments](Monotone/Moments.lean) and [iteration](Monotone/Iteration.lean) | Monotonicity, triggers, balance and spectral masses of the control average. Adaptive composition given local mean and moment bounds. Numerical contraction, including thirteen iterations and the doubling step. |
| [Face sampling](Monotone/Faces.lean) and [placement](Monotone/Placement.lean) | Reducing an ordinary tree to a specified face, cardinality and width bounds for a finite weighted average, the injection counting favorable permutations, and a bound for a finite catalogue with a common seed space. |
| [Transition loss](Monotone/LocalLoss.lean) and [a fresh ignored bit](Monotone/Hidden.lean) | Under the stated majority conditions, every optimal single-test plan has only one-labeled leaves, and the comparison penalty has a lower bound. The cut inequalities and pairing of fresh inputs are checked separately. |

## Partial certificate and incidence arguments

* [Packing](Monotone/Packing.lean) derives a high relative occurrence on one side from a homogeneous fractional packing bound. Nonnegative rational weights, repeated rows and nonempty lists with positive total weight are allowed. The sign-degree inequality attributed to Kothari and coauthors is used in the paper only.
* [Chains](Monotone/Chains.lean) assigns an input to a cherry under the last test. Favorable coordinates in the preceding path form nested sets at a common cherry. On witnessed extreme points all but at most one favorable position belongs to that set.
* [Cone](Monotone/Cone.lean) proves a product lower bound for a separating tree on disjoint partial problems. The direction is encoded by true. The child price functional must satisfy the four clauses of `Prices`. The combined induction yields at most twice the tree’s cherry count for the product of these prices. The paper derives the hypotheses from the defining recurrences and proves the stronger directional version.
* [Bill](Monotone/Bill.lean) checks one-step multiplication of prices, halving over successive groups of charges and the bound allowing the last charge to consume all remaining weight.
* [Leader](Monotone/Leader.lean) proves private edges and minimal transversals for the stated negative traces. It also proves that a tree path is determined by the set of tested zeros. [Selector](Monotone/Selector.lean) checks the collision sum and the finite product bound when a set of blocks is missed by an adaptive path. In that lemma the fiber is selected by the terminal address.

The Lean results do not formalize the complete oracle programs, discovery of all relevant modules, the deletion algorithms, the threshold-degree theorem, or the asymptotic probability and complexity arguments. These remain written proofs.

## Groups and restricted descriptions

* [Reserves](Monotone/Reserves.lean) proves the branch selection, multiplication of the comparison bounds along a trace, and numerical inequalities for merging two groups. [ClassSum](Monotone/ClassSum.lean) proves the inequality for the whole sum from the group comparisons and disjoint nonempty constituent sets. Building the trace and the count partition from partial lists remains a written argument.
* [SixRows](Monotone/SixRows.lean) checks the four six-bit truth tables in hexadecimal, the lattice identities, support, counts on low faces and depth-five certificates. [Committed](Monotone/Committed.lean) proves equality on active slots, removal of unnecessary commitments and the implication from needing every clique in one block to touching only its neighbors elsewhere.
* [Frontier](Monotone/Frontier.lean) covers the discrepancy inequality for stopping once on every path of a plan with repeated tests. It also checks the monotone choice from a positively associated two-by-two table and an exact projection under a joint-realization hypothesis. The adversarial induction, stream probabilities, asymptotic estimates and the complete learner use the [paper proof](../symmetries.pdf).

## Searches on gate inputs

* [Slot](Monotone/Slot.lean) defines the minimum cherry count of a satisfiable partial problem by optimization over ordinary trees. `Slot.separator` turns a separating tree on disjoint blocks into a logical tree with bounded product of costs. Every block has both labels and has a separating tree. The raw tree needs to be correct on every preimage of a prescribed logical input. The proof does not assume agreement on unprescribed inputs.
* [Ranked](Monotone/Ranked.lean) checks the bound on the number of sets of the same size with no greater product, given an injection into the hidden slots respecting costs and prices. [Shortlist](Monotone/Shortlist.lean) gives one separator whose visited sets, including every subset of every path, survive a sufficiently large budget. Its separate coverage lemma excludes unseen relevant coordinates when valid traces cover all completions.
* [Defer](Monotone/Defer.lean) records a simulated prefix, the possible control words and the number of control mistakes. Given the projection condition at the two extreme control words, two distinct data projections cannot remain possible at a simulated leaf. The prefix bound charges a data input that must be requested on some compatible continuation. [Phases](Monotone/Phases.lean) checks the fee inequalities given the path products and directional comparison.

The identification of the required modules, the equal-size price estimate, the construction of a minimum chain partition, the complete scheduling argument and the time analysis use the [written proof](../subsets.pdf).

## Locating the surviving data inputs

* [Cancel](Monotone/Cancel.lean) proves that dropping all words whose paths miss a member of a prescribed set preserves the alternating sum on a face. The assumptions specify closure under those flips and the sign change. `Survey.last_probe` bounds a prefix through the next control probe when a compatible continuation can still read the set. It uses the supplied comparison inequalities on complete paths.
* [SurveyFace](Monotone/SurveyFace.lean) proves the two support tests for conjunctions and disjunctions, given nonempty requested coordinates and signed faces at both constant exteriors. `Survey.either` checks containment and `Survey.both` checks equality.
* [Heavy](Monotone/Heavy.lean) checks how much of a large support a completed run retains by dropping inexpensive slots, and why the specified mistake threshold cannot interrupt a forcing path. [Powered](Monotone/Powered.lean) proves the fee calculations with a variable common scale, including the spare unit on paths that avoid a single large child.

The existence of the colored simulation, the weighted graph procedure, the search for controls and the full running time are established in the [manuscript](../sections.pdf). The Lean interface does not claim an end-to-end proof of the executable.

## Weighted hitting sets and discounted probes

The [paper](../histories.pdf) uses the following components.

| Source | Verified statement and its scope |
| --- | --- |
| [Hits](Monotone/Hits.lean) | When a Boolean predicate is constant on the simulated cylinder, its live section supports meet the fictitious pins. Arbitrary actual replies on queried positions preserve determination on the remainder. Includes the special case of a single surviving projection. |
| [Deductions](Monotone/Deductions.lean) | A minimum deduction keeps the weights feasible and makes the selected vertex tight, including on a zero deduction. Feasibility on a competing set, tightness on the selected set and the size bound give the factor $r$. |
| [LastRead](Monotone/LastRead.lean) | Flipping the last first visit to a required set preserves visits to all its members. The single-zero test for conjunction follows even at odd arity. |
| [Margin](Monotone/Margin.lean) | The two support bounds, additive score and overflow estimates, abandonment credit, replay and the price inequality for a whole slot. |
| [Discount](Monotone/Discount.lean) | The raw prediction rule, substitution of return trees, rank after truncation and a bound on the number of uniform inputs in error. `guarantee` assumes a fresh tree, the fee bound and correct early answers. |

The choice of a covering experiment from an unknown comparison plan, transfer through hidden slot groups, the enumeration of records and total running time remain written proofs. No verified synthesis procedure is extracted from these modules.

## Exact selectors and relevance

The [selector paper](../selectors.pdf) uses two comparisons, each with one charged sign. These files add 49 named results.

* [Direction](Monotone/Direction.lean) minimizes each sign's count over ordinary trees agreeing with a partial function. It proves restriction, splitting and the product budget.
* [SelectorCost](Monotone/SelectorCost.lean) simulates a raw tree by a control tree. It requires the comparator to agree on the given control domain and the slot specifications to be feasible and to attain the charged sign. The resulting `Port.Cover` tracks a price dominating each compatible slot on a charged exit.
* [SelectorJoin](Monotone/SelectorJoin.lean) proves that the ordered name map gives one continuing name on a consistent intersection. `Port.continuations` bounds the total product charge. [SelectorTree](Monotone/SelectorTree.lean) also pays for constant leaves and constructs an ordinary tree. In `Port.ordered_tree` there are $r$ control bits, both answers are attainable in each slot, and two raw comparators have positive counts $a,b$ on the respective signs. Given slot trees of size at most $K$ times each slot's product, $K\ge 1$, the result has at most $(2r+K)ab$ leaves. Its output is the selector applied to the supplied slot trees. Correctness of those trees for their intended children and recursion on the canonical decomposition are separate obligations.
* [WitnessPlay](Monotone/WitnessPlay.lean) shows that a failed phase with coverage of all short patterns among earlier positions discovers a new witness bit. It bounds discoveries given a per-run allowance. The construction of the lists and its runtime use the written proof.
* [BoardCuts](Monotone/BoardCuts.lean) handles strict intersection, packing, equal signatures and admissible complements. [PointerGate](Monotone/PointerGate.lean) derives monotonicity, the section form and the projection identity from the order and incompatibility requirements of `BoardGate.Rules`. The encoding instantiating the requirements is analyzed in the paper.
* [Traffic](Monotone/Traffic.lean) verifies a finite volume comparison via edit sets and a count of probes across levels. The adaptive exposure argument, probability and asymptotic estimates, the discovery algorithm and the endpoint optimization remain written proofs.

## Vertex integrity and one-sign learning

The five new files add 32 named statements. They check parts of the two [graph](../integrity.pdf) and [learning](../interleaving.pdf) arguments.

* [Boundary](Monotone/Boundary.lean) proves submodularity of exterior boundary size plus the number of inside marks. A minimizing set can enlarge a competitor without increasing boundary or cost. The file also proves the charge for original boundary vertices that become internal.
* [Thinning](Monotone/Thinning.lean) bounds the list of traces given a pool of enlargements. It proves that a trace shrinking too far crosses the tracked size and is recorded with the correct final count. The integer cost bound includes batches inserted after a decision.
* [Serial](Monotone/Serial.lean) proves the product lower bound for zero leaves on two disjoint partial problems with arbitrary interleaving. The matching tree evaluates correctly. The identities for both signs charge every copy of the continuation.
* [DownCut](Monotone/DownCut.lean) proves the two-color cut inequality by dimension induction on actual Boolean cubes. It counts edges and uses the ambient cube size in the normalization.
* [Race](Monotone/Race.lean) proves the lower comparison for an increasing event with rational probabilities and one adaptive test per step. Its inputs include the local inequalities for optimal failure probability and terminal domination. The proof establishes affinity and monotonicity of the independent expectation used for this comparison.

The files leave the flow algorithm, numerical tail estimates, conditional sampling and sorting, identification of a complete list, implementation correspondence, and the complete learner and runtime theorems to the written proofs. In particular, no unconditional polynomial-time learning theorem is asserted in Lean.

## Lookahead and stopping

[The paper](../lookahead.pdf) has three new formal components. They use rational quantities and explicit finite hypotheses.

* [Lookahead](Monotone/Lookahead.lean) proves convexity of the quadratic gain and a Jensen inequality on a pair of conditional means at each leaf of a fair, variable-depth experiment. Given an experiment avoiding a bit and the two bounds for adding the bit before or after it, ``Experiment.reserve`` proves both comparisons in Lemma 2.1. The file also checks the arithmetic for a weak first test, frequency loss and replacing the first test in a spectral comparison.
* [Forecast](Monotone/Forecast.lean) compares stopping optimally with observing a fixed number of fair answers. If each step removes one remaining position and the conditional drift is nonnegative up to the specified level and nonpositive afterwards, ``peak`` gives equality with the value at that level. The variance comparison and the quadratic moment identity are separate statements.
* [Telescope](Monotone/Telescope.lean) sums local expected changes, charges and losses over a finite adaptive tree with arbitrary stopping. It also checks how to transfer a near-optimal score between nearby targets and the final probability subtraction.

The written proof establishes the hypotheses for these targets. The entropy calculation, majority concentration, switch and address constructions, conditional laws, Fourier argument, selector identification and asymptotic lower bound are outside this formal coverage. No Lean claim asserts the entire learning theorem.

## Nested matroid gates

Six modules add 25 named results for the [dependence paper](../matroid.pdf).

* [Augment](Monotone/Augment.lean) and [BaseWindow](Monotone/BaseWindow.lean) give the three-element obstruction from a failure of augmentation, extension, preservation of relevance in the stated no-coloop setting, and the count of distinct bases between two bases. A coloop is an element in every base.
* [WeightedCherry](Monotone/WeightedCherry.lean) constructs the comparison on disjoint partial problems. [BasisPaths](Monotone/BasisPaths.lean) sums prices over paths with distinct destinations. The hypotheses on those destinations matter. The application identifies the paths in the text.
* [MatroidFee](Monotone/MatroidFee.lean) and [LocalControl](Monotone/LocalControl.lean) prove the integer estimates that combine the bounds, including omitted controls and one dominant child. They take the relevant inequalities as assumptions. They do not construct the learner.

The oracle and module searches, the choice of uncharged and charged steps in the prediction argument, and the complete running-time and correctness theorems remain written proofs. The Lean declarations, Python experiments and independent reading cover different parts of the argument.

## Switching between matroid tests

The [paper](../orientations.pdf) has 33 additional public statements in seven modules. The statements about costs assume explicitly the structural or numerical premises their proofs use.

| Modules | What Lean checks |
| --- | --- |
| [Opposite](Monotone/Opposite.lean) and [MiddleSwap](Monotone/MiddleSwap.lean) | How opposite pins meet a control, the two center restrictions, the two shifts of a middle cutoff, complementarity consequences and the odd order. |
| [CoreTypes](Monotone/CoreTypes.lean) and [Punctured](Monotone/Punctured.lean) | Parallel partners under specified deletion and contraction conditions, agreement around six cross slices, the count of switches, exchange with one missing base and the rim family. |
| [GridSwitch](Monotone/GridSwitch.lean) and [ControlCharge](Monotone/ControlCharge.lean) | The board's monotonicity and price comparison, history counts given the branching recurrence, omitted controls and the fallback width calculation. |
| [StateCut](Monotone/StateCut.lean) | The risk in a state with one prediction, the conditional second moment, the repeated-witness estimate given a variance budget, and the cut and final error arithmetic. |

The identification of the two large minimal forms, the entropy and graph arguments, and end-to-end correctness of the search and compilation remain mathematical proofs. The Python and C++17 programs have separate executable checks.

## Hidden addresses and pivot orders

The [paper](../pivots.pdf) adds 35 public statements across six modules. The consumer checks include eighteen changed conclusions for these modules.

| File | What is proved |
| --- | --- |
| [RuleSupport](Monotone/RuleSupport.lean) | A matched rule uses a subset of the surviving positions. Under maximality its activation depends only on the hidden controls. |
| [RuleCount](Monotone/RuleCount.lean) | Two exterior corners certify a key by monotonicity. Named supports are unique, disjoint events give the stated weighted count, and a branching recurrence bounds histories. A group charge pays for every copy. |
| [PivotWalk](Monotone/PivotWalk.lean) | Counting changes, departures and returns under the specified hypotheses, and the bound on remaining band positions. |
| [ColourEdge](Monotone/ColourEdge.lean) | Recovering a replacement from the two signed residues and counting distinct color links. |
| [RoleCounts](Monotone/RoleCounts.lean) | Early and late probe bounds, summing disjoint costs, overlap across intervals, distribution of middle words, and two numerical margins. |
| [MajorityMoment](Monotone/MajorityMoment.lean) | The expansion of the second moment under the required moment assumptions, the two contraction estimates and the last error conversion. |

The formal results do not implement the activation learner. The key search and universal families, probability estimates, growing hierarchy, window comparison and the complete end-to-end learning and lower bound theorems are written proofs. The [experiments](../code/README.md#hidden-addresses-and-pivot-orders) test the executable code separately.

## Bounded occurrence at every gate

[Paper](../bounded.pdf) · [The ninth question](../bounded/) · [Algorithm](../code/bounded.py)

Seven modules add **46 named results** and 34 independent type consumers. The checks use the same mathlib pin and axiom allowlist as the earlier results. For each consumer an altered claim must produce a type mismatch at the intended site.

| Component | Checked statements and hypotheses |
| --- | --- |
| [MarkRounding](Monotone/MarkRounding.lean) · 7 | Rounding the coordinates of a separately affine objective on a cube. The cross terms use different coordinates. |
| [RowSelection](Monotone/RowSelection.lean) · 6 | Coverage, loss from a collision and the resulting selection bound under the finite incidence and price hypotheses. |
| [ScanPrices](Monotone/ScanPrices.lean) · 7 | The earliest competing row, the stopping condition and numerical bounds on deletion, price and residual totals. |
| [GroupGame](Monotone/GroupGame.lean) · 4 | A query-tree transformation for a conjunction group. A lifted input witnesses its value and bill. |
| [StageBudget](Monotone/StageBudget.lean) · 8 | Geometric sums, capped child prices and the arithmetic that pays for scans. |
| [Forgotten](Monotone/Forgotten.lean) · 6 | Real inputs satisfy their pins. A trigger is irrelevant if all its incident rows fail. A previous confirmation continues to count after a later failure. Witness and multiplicity hypotheses give credit for distinct probes. |
| [TriggerFee](Monotone/TriggerFee.lean) · 8 | Rank decreases along a list, credit and the fee inequalities, including a sole cheap or tagged child. |

The formal proofs work on finite sets, explicit query trees and numerical hypotheses. They do not construct the hidden decomposition, prove the complete search count or verify the composite learner. Those parts are in [Sections 2, 7 and 9](../bounded.pdf#page=4) and the cited papers.

## Accounting for failed tests

[Paper](../paired.pdf) · [Worked example](../paired/) · [Python learner](../code/paired.py) · [Verification and contributions](../verification.md)

A comparison tree may miss one of the questions the learner actually asked. Which costs are still available after removing tests from that comparison? The following seven modules add 31 named results and 23 altered-statement checks.

| File | What the proof establishes |
| --- | --- |
| [PairLift](Monotone/PairLift.lean) | Simulate a wrong first prediction on every fresh pair, leaving the pair false. The high-only strategy has a coherent completion. Its charge includes every pair it examined. |
| [FailureCover](Monotone/FailureCover.lean) | A zero transcript must touch each representative row. Under the forcing and occurrence hypotheses, the bound survives deleting any subset of the high questions. |
| [RowBudget](Monotone/RowBudget.lean) | Bound the votes and the number of pending rows. Combine the allowances from two different maximum-cost paths under the stated path hypotheses. |
| [ShortPrice](Monotone/ShortPrice.lean) | A fresh tree for an increasing function yields a one-sided certificate of length at most its rank. The threshold test at a complete gate covers all subsets. |
| [DisjointPlay](Monotone/DisjointPlay.lean) | A successor contract produces a zero path paying the sum of component values. Bound the number of large charges on an affordable path. |
| [EarlyScan](Monotone/EarlyScan.lean) | An enabled row must be touched even if it became redundant. Bound the early scan cost given the reserve and prove the recursive leaf calculation. |
| [PriceScan](Monotone/PriceScan.lean) | A price check at each position covers a prefix that stopped earlier. Given a witness map of bounded multiplicity, split its charges between removed and retained probes and verify the resulting fee inequality. |

The [proof on pages 11–13](../paired.pdf#page=11) supplies the extraction of pairs and the two comparison trees. The [later price argument](../paired.pdf#page=25) chooses the witnesses in the comparison. Their existence in that application, the global learning and runtime arguments, the transfer of hypotheses and the family separation remain written proofs. The Lean development checks specified components and has no claim to verify the Python or JavaScript implementations.

## Nested bounded-occurrence gates

The [paper](../guards.pdf) uses a product coefficient to force an exact tree to read every position at once. [`GatePath.all_queries`](Monotone/GatePath.lean) gives an actual input with this property under the following hypotheses.

* Each group is an OR of its rows. Each row is a set of positions required to be one. The tree computes the OR of all the groups.
* The full position set contains a row from each group. Deleting any one position destroys that property.
* Each group has a designated position absent from the rows of every other group.

The learner comparison meets the second condition by keeping a minimal set of low positions that enables all surviving groups. Each high position is required by at least one of those groups. These conditions refer to a restricted comparison problem. They need not hold for the original tree.

| Module | What is checked |
| --- | --- |
| [PrivateMarks](Monotone/PrivateMarks.lean) | A signed sum cancels across an unused bit. Complementary factors can be replaced one at a time. A nonzero sum produces an input on which every needed position is asked, even with repeated queries. |
| [GatePath](Monotone/GatePath.lean) | Minimality gives a mandatory position witness, simultaneous success only at the all-ones point, and the full path result. Also the arithmetic for shrinking groups and counting prime passages. |
| [MarkSearch](Monotone/MarkSearch.lean) | A valid extension exists exactly when whole columns partition the required blocks. The transfer proof assumes the stated trace and column properties of the expansion. |
| [GuardWeight](Monotone/GuardWeight.lean) | Incidence and price charges, with the final bound for weighted depth given the loss and survival inequalities. |
| [GuardFee](Monotone/GuardFee.lean) | Vote retirement, prescribed fee inequalities, priority replay and leaf count from disjoint volumes. |
| [GroupOrder](Monotone/GroupOrder.lean) | Exchanges of directions, counts with prescribed weights, exceptional mass, and the conversion from a depth tail to a leaf bound. |
| [CurrentScore](Monotone/CurrentScore.lean) | Injectivity of erasure on an antichain, the two inequalities for directional weights and the quantitative margins on both sides given the stated counts. |

These seven modules add 40 named results and 26 altered-statement tests. The exact tree in the full path theorem is an input to the theorem. The files do not certify membership discovery, identification of the hidden formula, the whole rank induction, the probabilistic estimates of the lower bound, the running Python code or the unrestricted question.

## Learning from changing edges

The [paper](../transcripts.pdf) is a mathematical proof. Five modules add 19 checked statements, with 12 new uses in [Acceptance.lean](Acceptance.lean) and a rejected altered conclusion for each use.

| Module | What it checks |
| --- | --- |
| [Transcript](Monotone/Transcript.lean) | Moving the center by less than three quarters, protecting the previous answers by quadrupling weights, the two forced endpoints outside the exceptional set and the incidence sum with a cap on each direction. |
| [Deletion](Monotone/Deletion.lean) | The arithmetic–geometric mean bound and its application to the probability of avoiding deletion, given the factor probabilities and the expected number of deletions. |
| [Localization](Monotone/Localization.lean) | The strict comparison of far and near bounds given the kernel and growth estimates, and the next cost calculation. |
| [Scaling](Monotone/Scaling.lean) | The gain after clipping, total cost given shares and loads, protection by capped movements, and the strict union bound given the integrated inequalities. |
| [Tribes](Monotone/Tribes.lean) | The Bernoulli estimates and both strict inequalities for testing a fresh block. |

The numerical statements use rationals. The real-rootedness, selector and Chebyshev arguments, allocation existence, differentiation, real probability estimates, full program, lifting, bounded-occurrence and asymptotic lower-bound proofs are outside this formalization. The proof checker does not run or verify the Python learner.

## Comparing small rules

The [paper](../markers.pdf) has three results. The following are proofs of component statements in Lean 4.19.0.

* [MarkerKey](Monotone/MarkerKey.lean) checks how a minimal set of pins forcing a named table restricts the possible data and control positions. Two pure markers with incompatible support requirements must have opposite pins on a control. [MarkerSpread](Monotone/MarkerSpread.lean) derives the conflict result from the support assumptions and reduces the neighborhood of a larger marker to sets of size $a+1$.
* [MarkerVote](Monotone/MarkerVote.lean) sums the pair weights and proves a sorted prefix has the required density of controls by discrete summation by parts. It uses natural weights after a common rescaling. The existing [counting lemmas](Monotone/RuleCount.lean) also cover branch histories and copying when their charge hypotheses hold.
* [GridTerms](Monotone/GridTerms.lean) double counts subsets of agreement rows, proves the single-winner estimate from the factorial count, and checks the numerical early-leaf implication. It assumes the mass bounds in the last step. [Overlap](Monotone/Overlap.lean) bounds how much weight can be charged to one input and proves the weighted Cauchy inequality and its error consequence on finite rational arrays.

The five modules add 18 named checks and nine altered-consumer controls. The main search and its complete runtime, polynomial interpolation, local exploration, substitution of probability laws and asymptotic parameter choices remain paper proofs. An erroneous change to the conclusion of a consumer in [Acceptance.lean](Acceptance.lean) must fail at its own proof. The harness also checks axiom dependencies and kernel replay as above.

## Explicit assumptions at the interfaces

* `CubeTree.learner` assumes the builder contract `SoundBuilder` and an `Assembly` derivation with the given rank parameters. It also needs freshness and correctness before the horizon. It connects the exact query loop and rank comparison to the size and error calculation. The construction of these data from a hidden formula is in the [gate paper](../monotone.pdf).
* `RankSearch.terminal` takes a stopping test, a partial-label relation, a comparison tree and a promise set on which omitted coordinates are fixed. A rank-zero rejection must exhibit both comparison labels, and each early return must satisfy the permitted relation. The bound counts violations outside a supplied exceptional set. The [extremal-point paper](../profiles.pdf) supplies the witness tests, sparse term discovery, sample transfer, upper prefix search and complexity argument. Lean uses a fixed-label cutoff, allowing all points reaching it to count as errors.
* For [Forgetting tests](../restrictions.pdf), `Reset.comparator` concerns exact full-cube disagreement. The statistical estimators, polynomial recovery algorithm, and running times are written arguments. `Moments.adaptive` requires the local transition inequalities. The construction of the admissible local protocols and their application to actual query histories remain in the paper. The spectral check in `Ten.lean` uses kernel reduction.
* For [Choosing restrictions](../faces.pdf), the placement theorem takes the marked positions and their required values as data. The independent group probabilities, choice of parameters, concentration and connection to the sampling algorithm are written arguments. The plan theorem uses true distances and a majority condition on the entries and their one-bit sections. The bounded-error estimates and larger lookahead blocks are treated in the paper.
* The four-variable obstruction algorithm, the combined trial controller, the complete Python implementations, the greedy induction and the asymptotic time estimates are not fully formalized. These files give partial Lean coverage. They do not state a solution to the unrestricted problem.
