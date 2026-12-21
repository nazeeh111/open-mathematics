# Verification of the formula learner

## What is proved

[Theorem 1.2](threshold.pdf) uses two simultaneous promises. The target has a decision tree of at most $s$ leaves. It is also an increasing read-once composition of arbitrary gates of arity at most a fixed $d$ and unweighted thresholds of arbitrary arity. The algorithms receive neither representation. The tree returned can have more than $s$ leaves.

The proof of Theorem 2.3 compares a small face with the same face of the target. Theorem 3.1 adds a newly exposed variable to the current projection. This handles the case where pinning that variable merged several hidden groups at an AND or OR. There is no need to query an equivalence oracle. Theorem 5.1 gives an evaluation strategy within a factor $8(d+1)$ of minimum tree rank. Section 7 converts a bound on prediction mistakes into an explicit tree. For the threshold basis alone, Proposition 6.3 gives an alternative charging argument and the smaller constant 10 in the logarithmic bound.

The general monotone milestone is unresolved here. The algorithm needs a fixed arity bound on gates other than thresholds. It uses independence of the variables in distinct subtrees in both the identification and the rank proof. All complexity bounds and the unate extension are proved in the manuscript.

## Formal scope

The [Linux job](https://github.com/nazeeh111/open-mathematics/actions/runs/50697059814/job/156437180505) ran the [pinned workflow](https://github.com/nazeeh111/open-mathematics/blob/d72c33e9c5afcb44c8ec1dc00de3deb7b86580a8/.github/workflows/verify-23.yml) on [this verification commit](https://github.com/nazeeh111/open-mathematics/commit/d72c33e9c5afcb44c8ec1dc00de3deb7b86580a8) with Lean 4.19 and the project's mathlib revision. It checked 134 named results in 27 new modules, including the [conversion](../barrier/lean/Direct/FanOutput.lean). It separately typechecked [15 statements](../barrier/lean/FanAcceptance.lean), reproduced all five JSON reports, and rejected the 15 new [alterations](../barrier/lean/reject_changes.py). All 135 controls across the project suites were rejected. A mutation rejection checks agreement with the stated dependent type. It does not establish optimality of an exponent.

The [kernel replay](../barrier/lean/Replay.lean) covered 6,692 safe declarations from 367 project modules, with 4,925 unsafe or partial compiler declarations excluded. The only transitive axioms were `propext`, `Quot.sound` and `Classical.choice`. There are no unproved problem-specific axioms or proof placeholders. A separate local run starting at `Direct.FanOutput` checked all 134 theorem names among 514 safe declarations from the 29 modules it reaches.

| Component | Lean statement and scope |
| --- | --- |
| Comparator | [Uniqueness](../barrier/lean/Direct/FanAxis.lean) and [tree interpolation](../barrier/lean/Direct/FanTree.lean) bound complex values by the number of leaves even with repeated tests. |
| Finite differences | [Variation](../barrier/lean/Direct/FanCorners.lean), [central coefficient](../barrier/lean/Direct/FanFront.lean), [side probes](../barrier/lean/Direct/FanSides.lean) and [terminal projections](../barrier/lean/Direct/FanFloor.lean) prove the inequalities using a finite set of attainable values. |
| Gate cost | [Discrete weights](../barrier/lean/Direct/FanWeigh.lean), [composition](../barrier/lean/Direct/FanLedger.lean) and [the total](../barrier/lean/Direct/FanRose.lean) control the sum of the local weights. |
| Construction | [Sweep](../barrier/lean/Direct/FanMarch.lean), [disjoint substitution](../barrier/lean/Direct/FanFill.lean), [pure blocks](../barrier/lean/Direct/FanPorts.lean), [accounting](../barrier/lean/Direct/FanTally.lean) and [semantics](../barrier/lean/Direct/FanOutput.lean) derive freshness, reachable values and the charge bound. |
| Error and size | [Truncation](../barrier/lean/Direct/FanCut.lean), [uniform average](../barrier/lean/Direct/FanAverage.lean) and [error count](../barrier/lean/Direct/FanBounded.lean) bound the actual number of disagreements over the uniform cube and the leaf count. |

In the final theorem, `Fits` is an inductive derivation that builds normalized signed threshold strategies by disjoint composition. It specifies a fresh short-circuit tree and a record computed from the gate parameters. Its constructor requires only local legality, the side forms, child derivations and disjointness. The ordinary comparator is assumed to agree and to fit the supplied leaf budget. There is no assumption that the strategy has low cost. The proof derives that property. Conversion from an arbitrary threshold formula to this normal form, recovery from membership queries, Theorem 5.1 for mixed gates and the computational time analysis have written proofs. The Python implementation is tested independently of Lean.

## Replay history

An [initial run](https://github.com/nazeeh111/open-mathematics/actions/runs/50689629577/job/156413634511) detected duplicate generated equations. The definitions now share these equations. A [second run](https://github.com/nazeeh111/open-mathematics/actions/runs/50691610761/job/156419963309) exposed a nested recursor mismatch and name collisions between private helpers from different files. The gate records now use an ordinary inductive relation. The checker replays each module in import order into the preceding checked kernel environment. This preserves the original private names and keeps the elaborator's per-module lookup tables separate. A [third run](https://github.com/nazeeh111/open-mathematics/actions/runs/50693407085/job/156425630133) caught a lookup in the reset elaborator index. The final version checks accumulated declarations in the kernel, verifies all are present, recomputes transitive axioms and fails on a replay panic.

The previous [random-shifts job](https://github.com/nazeeh111/open-mathematics/actions/runs/50666833616/job/156341765529) had a successful exit with nine private-name panic messages. Comparing both raw logs, the [first clean run](https://github.com/nazeeh111/open-mathematics/actions/runs/50694174169/job/156428019696) covers all 938 previously reported theorem names and all 120 earlier mutations, with no such diagnostics.

From the problem directory with the pinned dependencies installed, run

~~~sh
cd barrier/lean
lake build Barrier Direct Profile
lake env lean -DwarningAsError=true FanAcceptance.lean
lake env lean -DwarningAsError=true --run Replay.lean all
python3 -BO reject_changes.py
~~~

## Executable checks

All scripts in the [reproduction instructions](README.md#reproduction) use explicit failure checks and deterministic fixtures. Normal and optimized Python executions gave the same bytes.

* [Mixed formulas](code/mixed.py) tests all increasing truth tables on zero to four variables, including constants. It compares projection tables against exhaustive restrictions on 1,780 choices of free coordinates and independently optimizes the ranks on 250 compositions. There were 148 equal-rank cases, 56 with a non-subcube enabling set. A nine-variable insertion example has multiple hidden groups. The reviewed implementation originally bounded side charges by $k+a$ even when that exceeded the number of cheap children. The repaired version uses the smaller bound from the paper. On 3-of-5 of five disjoint six-bit ANDs, the test now gives a cap of 5, depth 18 and 988 leaves. It checks that the unresolved mass is exactly $171/262144$ by testing both endpoints at every leaf. The 12-variable selector example used 2,060 distinct membership queries and returned 78 leaves. All 4,096 labels agree.
* [Threshold coefficients](code/gates.py) checks 2,870,592 parameter choices through fan-in 257 with integer arithmetic, including 233 explicit alternating averages and 1,062 side probes at small arity. [Hidden formulas](code/queries.py) checks 809 tree shapes on one through six variables, 45,570 labels and a target with 32 irrelevant variables. The optimum leaf count used for comparison is computed by an independent dynamic program on the small cubes.
* [Deep trees](code/deep.py) reproduces two recursion failures found during review, now using iterative code. It checks all leaves by both monotone endpoints. The 512-variable chain leaves a fraction $2^{-312}$ unfinished, and the 1,024-variable OR is exact. [Signed cases](code/pivotal.py) tests 809 hidden sign choices and the influence inequality. Its fixed seeds provide example executions only. The probability estimate is proved in Corollary 7.2.

## Review and contributions

Nazeeh Abdul-Hadi selected the problem, directed the constructive monotone investigation, chose the model and required independent checking, Lean verification and publication materials. OpenAI Codex developed the proofs and algorithms, wrote the manuscript and software, and ran the tests. Fresh-context model reviewers separately examined the gate calculation, the checking theorem, the insertion argument and the bounded-arity rank proof. The final independent manuscript review also covered the combination of unbounded thresholds and bounded gates. The checking proof incorporates their observation that a single shared pivotal edge determines the threshold after induction on the color classes. These are internal reviews. This work has not been externally refereed or submitted to arXiv here.

The [literature record](../direct/literature.md) distinguishes prior identification and composition results. The source package contains one self-contained LaTeX file. The two clean builds matched byte for byte and all 18 rendered pages were inspected.
