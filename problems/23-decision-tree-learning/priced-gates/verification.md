# Proof scope, sources and reproducibility

## Which problem this solves

[Theorem 1.2 and Corollary 1.3](search.pdf#page=3) apply to increasing functions on the uniform Boolean cube with a promise of an exact tree having at most $s$ leaves. The algorithm takes adaptive membership answers and returns a single ordinary tree. There is no promise about the size of a representation supplied to the learner. There is no such representation among the inputs. Accuracy is variable. The learner is deterministic and the size bound on its output counts every copy. Only the **time bound** involves the structural parameter $A$.

The price is defined from the minimum decision tree rank at a horizon on each module of a real child. This is a parameter of the target and the supplied leaf bound. The learner never solves that minimization. It computes an estimate $E$ on each completed block. At a provisional gate it uses the smallest $E-1$ in each class **per request** to restrict the search. The program pays the requested child's individual fee $K$ to certify its expanded rank. A class can have budget charge zero even if it has some costly members. Changing a zero to a positive charge or applying a charge just once could alter feasibility.

Three points matter for the proof.

1. A raw comparison tree can interleave bits of different children. [Lemma 2.1](search.pdf#page=4) projects it even when both logical outputs are permitted on some fibers. Neither endpoint of the partially learned gate needs a small exact tree.
2. The two provisional bounds hold also on the unmentioned bits. Expose both at a completed child, leaving all unmentioned coordinates free. A real child contributing a live trace cannot have an unseen relevant bit. Transpositions of a pivotal restriction must preserve both lists after every swapped row extreme has been tested. The injection in [Proposition 4.5](search.pdf#page=13) works even if the learner currently conflates several genuine classes.
3. An unaffordable live state is infeasible. A depth stop is allowed only after the required number of actions and a check for a forced answer. The program optimizes before expansion. Its depth bound includes copied continuations, individual tests inside runs and the full exact case when the cutoff is $n$.

[Proposition 7.1](search.pdf#page=19) separates the bound from counting all classes or charging individual slots. A useful remaining test is its logical address gate with the cyclic subformulas removed. Every data position then costs zero, yet a path of the control-first tree may use just one of exponentially many ordinary data positions. The learner counts many sets which that strategy would never reach. We have no polynomial bound on the work for every increasing target.

## Reproducible computation

Use the [commands in the README](README.md#reproduce-the-results) in a checkout with `gate-rank/code` present. The Python checks below run with optimization enabled. A failed `demand` raises an exception. The [standalone example](example.py) also evaluates two exported JSON trees independently on all $2^{18}$ words.

| Script and result | What is checked |
| --- | --- |
| [census.py](code/census.py) · [report](code/census.json) | All 7,780 monotone targets on zero through five bits. Supply the exact minimum leaf count from a separate unrestricted recurrence. Verify 245,472 labels, the completed lists, list recognition, rank and fee inequalities, local programs, fresh and unshared output, and truncation at every depth through the output depth. Of 1,326 quotient gaps, 43 were internal. |
| [projection.py](code/projection.py) · [report](code/projection.json) | Compare optimum weighted logical rank with optimum raw rank for each of $3^8$ three-slot partial rules in each of seven configurations. All 45,927 inequalities hold, with 1,912 strict. The raw search can interleave the blocks. |
| [traces.py](code/traces.py) · [report](code/traces.json) | Inspect active sections directly on all 114 fully relevant four-bit monotone targets and witnessed sublists. The 118 applicable comparisons include 12 provisional mergers. A further 54 comparisons have a genuinely unmentioned fifth bit. |
| [histories.py](code/histories.py) · [report](code/histories.json) | The four grouped actions agree with all next-prefix choices on 2,187 budgeted examples, including 763 infeasible ones. The grouped search visited 225,679 states and the unrestricted prefix search 871,197 in total. The tests include artificial child charges to isolate the local recurrence, a separate majority with a known fee of nine, and all 512 words of the nine-cycle. Its unique gap survives all swaps. With four unit-charge slots the first incomplete slice branches, visits 15 separator states and finds that gap. |
| [clocks.py](code/clocks.py) · [report](code/clocks.json) | Compare 16 list orders with unrestricted raw optima. On 247 bits a supplied local instance at deliberately short horizon 14 gives 15 unfinished leaves in the grouped strategy and unfinished mass $15/16384$. Also recover a ten-bit example by membership and check exact rendering of a 4,301-digit denominator. |
| [hidden.py](code/hidden.py) · [report](code/hidden.json) | The 18-bit example uses 2,211 distinct queries, produces 64 exact leaves and shortens to 46 at error $9/128$. Test its dual, a 16-bit example and an incomplete six-slot game. At the latter's valid cap the search rejects 48 over-budget moves and finds missing word 32767 of label zero. On the corresponding complete game the cap reduces plan states from 671 to 430 but increases separator states from 79 to 92. |
| [family.py](code/family.py) · [report](code/family.json) | Check the 12-bit cyclic block, all 4,095 pairs in the example's 91-slot logical gate and all 2,926 pairs of a 77-slot variant. Only the 120 pairs inside the common threshold group are transpositions in the first gate. The two smaller membership-only instances on 19 and 20 raw bits have exact trees of 299 and 47 leaves. |

The machine checks on a supplied logical game do not measure oracle recovery. The end-to-end runs give the learner only the numeric parameters and its callback. Checking all inputs or both extreme completions of a leaf happens after training. The control that checks a long decimal denominator exercises only the reporting code.

## Lean 4

The [Linux run](https://github.com/nazeeh111/open-mathematics/actions/runs/51991420789/job/160750315372) at [verification commit 9676520c](https://github.com/nazeeh111/open-mathematics/commit/9676520cda1ad2f5b348831a04f296d1ce816b5a) regenerated the seven reports byte for byte. Its [workflow](https://github.com/nazeeh111/open-mathematics/blob/9676520cda1ad2f5b348831a04f296d1ce816b5a/.github/workflows/verify-23.yml) also ran the earlier suites. The shared Lean files, all seven reports, learner sources and the three imported utilities agree with the verified snapshot.

The kernel replay checked **8,763 safe declarations from 559 project modules** with Lean 4.19.0. It excluded 5,831 unsafe or partial compiler declarations. The transitive audit reported exactly `propext`, `Quot.sound` and `Classical.choice`. All 244 rejection controls failed as intended. This development contributes 20 modules with 77 named theorem checks and 20 altered independent statements. No `sorry`, new axiom or problem-specific oracle theorem is used. The [independent statements](../barrier/lean/BudgetAcceptance.lean) can be read without running the learner.

| Files under [Direct](../barrier/lean/Direct/) | Scope |
| --- | --- |
| [Tree](../barrier/lean/Direct/BudgetTree.lean), [Fixing](../barrier/lean/Direct/BudgetFixing.lean), [Weight](../barrier/lean/Direct/BudgetWeight.lean) | Decision trees, rank, volume, pinning and the one-coordinate cost change on a fresh tree. |
| [Compose](../barrier/lean/Direct/BudgetCompose.lean), [Restricted](../barrier/lean/Direct/BudgetRestricted.lean), [Terminal](../barrier/lean/Direct/BudgetTerminal.lean), [Projection](../barrier/lean/Direct/BudgetProjection.lean) | A raw separator satisfying an arbitrary law on block values yields a fresh weighted logical tree. The path cost for a $2^b$-leaf witness is at most $b-1$ with natural subtraction. Blocks are represented by Boolean functions on a common coordinate type. Unequal finite blocks may be padded. |
| [Prune](../barrier/lean/Direct/BudgetPrune.lean), [Pairs](../barrier/lean/Direct/BudgetPairs.lean), [Complete](../barrier/lean/Direct/BudgetComplete.lean), [Demand](../barrier/lean/Direct/BudgetDemand.lean) | Restriction, the lower bound for an AND of charged slots and OR pairs, and sensitive coordinates on the all-ones path. |
| [Envelope](../barrier/lean/Direct/BudgetEnvelope.lean), [Trace](../barrier/lean/Direct/BudgetTrace.lean) | Full support forced by a live section where both endpoints agree, transitivity of modules, and selection from traces satisfying strong-node containment and primeness. |
| [Switch](../barrier/lean/Direct/BudgetSwitch.lean), [Screen](../barrier/lean/Direct/BudgetScreen.lean), [Classes](../barrier/lean/Direct/BudgetClasses.lean) | Transfer a transposition through fixed slots, prove that covered images of minimal rows force a listed image, and inject observed classes using the two defining implications for class equivalence. |
| [Ledger](../barrier/lean/Direct/BudgetLedger.lean), [Sets](../barrier/lean/Direct/BudgetSets.lean), [Product](../barrier/lean/Direct/BudgetProduct.lean), [Clock](../barrier/lean/Direct/BudgetClock.lean) | Rounding and aggregate fee bounds, injection of affordable subsets, counting the free choices, the integer product estimate and a bound for the individual-slot table. |

The last table describes the formal scope. In particular the class application uses local hypotheses on the identified restriction, minimal rows and class maps. The extraction of those data from the membership algorithm, the partitive decomposition, cost normalization, full running time, probability calculation and strict example separation are mathematical arguments in the manuscript. There is no claim of end-to-end formal verification of the software or of the general learning problem.

From `barrier/lean` in this checkout use the pinned toolchain and manifest. The complete negative suite takes considerably longer than checking the new statements.

```sh
lake build Barrier Direct Profile
lake env lean -DwarningAsError=true BudgetAcceptance.lean
lake env lean -DwarningAsError=true --run Replay.lean all
lake env lean -DwarningAsError=true --run Smoke.lean
python3 -BO reject_changes.py
```

Two earlier verification attempts caught a duplicated Lean equation generated in independent imports and a stale census after changing tie order. The defining module now generates the equation once. The final census records the deterministic order used in the code. The strict replay, comparison and negative checks were retained.

## Literature and scope of novelty

The [COLT question](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4) distinguishes the increasing case. The [almost-polynomial learner](https://arxiv.org/pdf/2109.00637#page=2) and the [Fourier learner](https://doi.org/10.1137/060669309) do not give variable-accuracy polynomial time with ordinary tree output for all such targets. The [prior audit](../prior/) checks Molei Wang's conditional obstruction for general targets. The pinned PDF's Git blob remained `7819c2954745aa7c162e94332c724b5c3a7e5f53` when checked at [the later upstream head](https://github.com/Lixiaoyiao/learning-theory-lean/tree/b8fa69814fe4b49fb7a5795e247aec2e554878a1). Its signed construction does not imply a monotone obstruction. The [mixed-depth audit](../direct/code/mixed_depth.py) concerns a proposed comparison-tree estimate. It does not exclude another learner.

The primary comparisons are [Dahiya and Mahajan, Theorem 6.5](https://arxiv.org/pdf/2209.12877#page=18), [weighted rank and the four choices](../gate-rank/monotone.pdf), [partial certificate lists](../gate-rank/certificates.pdf) and [hidden count classes](../gate-rank/symmetries.pdf). The new argument projects a partial rule, carries a computed charge across provisional blocks, and transfers class symmetries through a pivotal restriction. It bounds the search by affordable sets of classes of gate inputs, including during discovery. An interchangeable slot can be supplied by an entirely asymmetric subformula. The [fixed-width](../weighted-gates/), [nested graph](../graph-gates/) and [three-input](../three-inputs/) results retain their separate hypotheses.

The 26 December 2026 refresh used primary papers, arXiv title and subject searches, [OpenTCS](https://opentcs.cc/problems/properly-learning-decision-trees-in-polynomial-time/), public proof and repository searches and the [project audit](../gate-rank/literature.md). The indexed [Choosing restrictions](https://hexagonmath.org/2612.08262v1) listing describes the related search by face scores. Its abstract leaves general increasing targets open. Across the 29 advertised branch heads checked during this work, the later changes on main, the two-choice branch and the Legendre branch left the respective decision-tree subtrees unchanged. The other change was this verification branch. I found no proof settling the monotone question or giving this same class bound. This search cannot certify priority or absence.

A concurrent update added [Searching subsets of gate inputs](../gate-rank/subsets.pdf) at [dd3b3b21](https://github.com/nazeeh111/open-mathematics/commit/dd3b3b21bae087eb5fbec45c854301b423ce98ed). It also completes the provisional children before the parent. It uses cherry counts, equal-sized prime extensions and an option to defer data probes with a small vertex cover. [Proposition 7.2](search.pdf#page=21) shows why each bound can apply when the other is superpolynomial. With the two thresholds on a shared group, singleton inputs make the companion price family large and form a clique. With a single private literal per address, the controls cover every interaction, while this paper's class price is zero for every datum. The proofs compare the guarantees, without a lower bound on either learner. The companion's price, fixture, partial-rule, table, control, weight and nested-example replays were checked separately.

## Review and publication

Five independent internal AI reviews covered the initial price proof, the basic implementation, the class extension, the grouped program and the full manuscript. They led to the additive lower bound at complete nodes, an example with two thresholds on a shared group, stronger failure tests, an exact large-denominator formatter and clarifications to the count argument and the comparison with dominant tests. The revised article includes the full exterior-move argument.

The unbranded source archive contains `search.tex` alone with its bibliography. Two fresh builds from it using TeX Live 2026 produced identical PDFs with no warnings, underfull or overfull boxes. All 24 pages were inspected visually. The PDF has 20 embedded fonts, 90 resolved internal links and 17 external destinations for its 17 cited references.

| Artifact | SHA-256 |
| --- | --- |
| [search.tex](search.tex) | `64da51c0a5a01c39a9d9e51523d7bfed66f51ecaa6592a55a9109856c9a8314b` |
| [search.tar.gz](search.tar.gz) | `4b4186c0e76c1e0d1e43442af6601532f5bf695899e6e0bc4f22e8327b819490` |
| [search.pdf](search.pdf) | `f525580eaf691552189e784bfcfbd3e7b34d73550e4dd9218947c8c8c736a5c0` |

Nazeeh Abdul-Hadi selected the problem and directed the constructive emphasis, verification standards and publication requirements. Codex developed the proof, code, formalization and text. The reviews were internal. This work has not been externally refereed or submitted to arXiv or a journal.
