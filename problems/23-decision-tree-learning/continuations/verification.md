# Verification, scope and credit

[Preprint](paths.pdf) · [LaTeX archive](paths.tar.gz) · [Python learner](code/learn.py) · [Tree certificate](code/tree.json) · [Lean statements](../barrier/lean/TwinAcceptance.lean)

## The claim being tested

The target is an unknown increasing Boolean function of $n$ bits representable by some decision tree with at most $s$ leaves. The learner receives $n$, $s$, an accuracy $0<\epsilon<1$ and answers to its own membership queries. Success means returning an ordinary tree with uniform error at most $\epsilon$. The theorem allows more leaves than $s$. It is deterministic, so its success probability on the promised class is one.

* [Theorem 1.2](paths.pdf#page=3) gives polynomial total time when every canonical prime quotient has an order-three control set of logarithmic cost and its large children have comparable minimum cherry counts. Each test with two leaf children is a cherry. The minimum is taken in an exact tree on the original bits. Neither the number of controls nor the minima are supplied. There is no size condition at pure AND and OR nodes.
* With $v$ the count at the parent, fix an integer $a\ge4$ and an integer $b\ge0$. Counts strictly above $v^{1-1/a}$ must lie within a factor $2^b$ of one another at that gate. Smaller counts are unrestricted. This includes one arbitrarily large child per prime gate. For a guarantee with a fixed positive exponent $\gamma$, taking $a=\max(4,\lceil1/\gamma\rceil)$ only narrows the set of large children. One can round the base-two logarithm of the fixed factor up to an integer.
* The [compilation](paths.pdf#page=17) bounds the worst-case number of wrong predictions on expanded paths. It charges all copies when writing the tree. The cutoff is applied to raw tests, including tests inside child calls. The search time includes obtaining the two certificate lists, finding gates, selecting controls, unsuccessful trials and writing the output.
* The [comparison](paths.pdf#page=22) separates **named sufficient conditions**. The example escapes [Theorem 1.7](../two-data/simulations.pdf#page=5) and every fixed level bound of the [weighted method](../gate-rank/histories.pdf) with the stated budget. The earlier paper also gives a more general fee argument in Sections 6–7. On this family one can use the square-root guarantee on each partner independently, then invoke that argument. The new proof does not require separate estimates for the partners.
* For arbitrary increasing targets the query count and output size remain polynomial. Total computation can still be exponential. The theorem leaves two open cases, large children of widely different sizes and prime gates that lack logarithmic controls. Neither issue is a lower bound for all possible learners.

## Reproduce the tests

Run the following from this directory with Python 3.10 or later. These scripts use the standard library and the adjacent [two-data](../two-data/code/) and [gate-rank](../gate-rank/code/) directories. The learner uses the control search of order three and the price search. Its guarantee does not include every alternative from the earlier papers.

```sh
set -eu
out=$(mktemp -d)
python3 -BO code/example.py tree > "$out/tree.json"
cmp code/tree.json "$out/tree.json"
for tool in comparison frozen signals example inspect_tree enumerate_targets cutoff_check reconstruct return_path
do
    python3 -BO "code/$tool.py" > "$out/$tool.json"
    cmp "code/$tool.json" "$out/$tool.json"
done
```

### Tests on actual membership problems

| Check | Result |
| --- | --- |
| [Complete census](code/enumerate_targets.py) · [report](code/enumerate_targets.json) | On 7,780 increasing tables through dimension five the supplied bound was the minimum exact leaf count, computed by a separate cofactor recursion. At accuracy $1/16$ all 245,472 labels agreed, with 226,634 queries during training. |
| [Cutoff](code/cutoff_check.py) · [report](code/cutoff_check.json) | The OR of a three-bit majority and a disjoint AND of thirteen bits has a 45-leaf tree. At accuracy $1/2$ the learner used 549 queries. It returned 34 leaves at depth at most 12. All four errors in 65,536 words were at three unresolved leaves, of total mass $3/4096$. |
| [Selector](code/example.py) · [report](code/example.json) | On 26 bits with $s=52080$ and accuracy $1/8$, 14,885 queries gave 227 positive and 378 negative primes. The root fee was nine. The [written tree](code/tree.json) has 5,092 leaves of depth at most 22. |
| [Separate evaluator](code/inspect_tree.py) · [report](code/inspect_tree.json) | The checker reads the written tree and implements the target separately. On each one-leaf it tests the least word reaching it. On each zero-leaf it tests the greatest such word. By monotonicity this certifies all 67,108,864 inputs. There are 2,466 positive leaves covering 35,888,656 inputs. On 315 leaves, covering 1,835,008 words, the queried data blocks fit in no one possible address support. |
| [Reconstruction](code/reconstruct.py) · [report](code/reconstruct.json) | Direct substitution builds the prime lists separately from recovery. With the same decomposition and compilation routines the unique minimum among 102 feasible control sets consists of the four address slots. Its cost is four, and recompilation reproduces the entire tree. |

The counters in [learn.py](code/learn.py) distinguish several decisions. `wins` counts choices over the price search, including those made in abandoned trials. `new_only` counts the cases where that price trial had no plan. `accepted_wins` counts such selections in the successful trial, including children that may later be split into controls. `new_root` refers only to the root of the accepted plan. It can equal one on majority of three while the number of extra masks is zero. The 6,141 selected roots in the census likewise do not show that any extra masks were needed. The local comparison and executed paths give distinct evidence.

### Tests of the argument

| Check | Result |
| --- | --- |
| [Two local games](code/comparison.py) · [report](code/comparison.json) | A recursion over truth-table intervals and the program using prime lists agree. With the same controls and fees the minimum drops from ten to nine with the intersection of sources and sinks, and from eight to seven with the light matching in a second example. Suppressing the specified change restores the previous fee. The optimum with no restriction on data sets is nine and seven, respectively. These are local fees, with no assertion of optimality for the raw number of leaves. |
| [Homogeneous measurements](code/signals.py) · [report](code/signals.json) | On 21,795 ordered comparisons of profiles on at most three positions, all 2,840 agreements in both measurements gave a common support. The exterior words were also tested on all 4,096 loopless directed graphs on four vertices. |
| [Isolated prefixes](code/frozen.py) · [report](code/frozen.json) | The two retained prefixes, differing by one outside test, pay for the common positions on every continuation. At each of three values of $r$ all 4,096 words agree with the formal table. The allowance of 196 versus $r+6$ illustrates an inequality on a separate trace. The first experiment would already read the address here. |
| [A reachable return](code/return_path.py) · [report](code/return_path.json) | The 17-bit virtual game in Section 10 includes four more inputs of weight 49. With preparation first at a tie, every one of the 16 searches at 48 stops before asking a control. The real prefix reads two unit positions and the low address bit. The active profiles disappear. All 16 searches at 96 now finish and the two measurements are 1 and 0. The pair and third position are still free. The allowance is 301 versus $r+6$. The comparison is checked on every one of 131,072 inputs for each of three weights. |

In the last two tests the prices are specified parameters of a virtual comparison. They are not computed optima for an implementation on larger Boolean blocks. The reachable example includes both orientations of the unequal real replies. Lowering 49 to 48 lets the first search reach the address and fails the readiness check. Charging the large request on every homogeneous majority path also fails the capacity check. Both changes were tested in memory. The runs do not change the proof's hypotheses.

## Lean 4

The files under [barrier/lean](../barrier/lean/) use Lean 4.19.0. There are 20 new proof modules and 15 separately stated results in [TwinAcceptance.lean](../barrier/lean/TwinAcceptance.lean). They have the following scope.

* [Square](../barrier/lean/Direct/TwinSquare.lean), [Record](../barrier/lean/Direct/TwinRecord.lean), [Identify](../barrier/lean/Direct/TwinIdentify.lean) and [Stack](../barrier/lean/Direct/TwinStack.lean) prove what common measurements determine for comparable profiles with a specified pair and at most one further position. [Hidden](../barrier/lean/Direct/TwinHidden.lean) and [Graph](../barrier/lean/Direct/TwinGraph.lean) check the two orientations and the assignments on sources and sinks.
* [Local](../barrier/lean/Direct/TwinLocal.lean), [Force](../barrier/lean/Direct/TwinForce.lean) and [Continue](../barrier/lean/Direct/TwinContinue.lean) prove by induction that a nonzero signed difference forces a path to inspect every member of the face. When the face is disjoint from a given prefix the path can be chosen through that very prefix, including any fictitious answers.
* [Capacity](../barrier/lean/Direct/TwinCapacity.lean), [Seal](../barrier/lean/Direct/TwinSeal.lean), [Reserve](../barrier/lean/Direct/TwinReserve.lean) and [Miss](../barrier/lean/Direct/TwinMiss.lean) treat a weighted comparison satisfying the three explicit capacity inequalities. In particular `CheckTwin.unbought` verifies the sharper prefix estimate in [Lemma 7.1](paths.pdf#page=17) and excludes an intervening large query. [Margins](../barrier/lean/Direct/TwinMargins.lean) and [Remainder](../barrier/lean/Direct/TwinRemainder.lean) treat the numerical estimates, including both cases after equation (19).
* [Corners](../barrier/lean/Direct/TwinCorners.lean) proves the extremal-word certificate used by the independent evaluator. [Length](../barrier/lean/Direct/TwinLength.lean), [Flip](../barrier/lean/Direct/TwinFlip.lean), [Volume](../barrier/lean/Direct/TwinVolume.lean) and [Output](../barrier/lean/Direct/TwinOutput.lean) establish the uniform tail by pairing Boolean words across a fresh test. In `CheckTwin.fair` the full-cube error count is at most a $2^{-k}$ fraction if every path has at most $m$ mistakes and the short paths of length below $3(m+k)$ pass their extreme-word checks. The exact case at the dimension cap follows from `CheckTwin.corners`.

The formal work consists of component theorems. The comparison bounds are hypotheses on a tree in the lemmas that use them. The written proof derives the comparison, explains the interleaving and its termination, proves that the catalogue contains the required choices, charges the fees through the hidden formula, and establishes the hypotheses of the uniform bound at output. These steps, list recovery, running time, the separation family and the Python implementation do not have end-to-end formal verification.

With the pinned dependencies installed, run

```sh
cd ../barrier/lean
lake build Barrier Direct Profile
lake env lean -DwarningAsError=true TwinAcceptance.lean
lake env lean -DwarningAsError=true --run Replay.lean all
lake env lean -DwarningAsError=true --run Smoke.lean
python3 -BO reject_changes.py
```

The first clean run caught a duplicated compiler-generated equation for `Test.toll`. Importing the module that already provides the equation fixed it. The [replay checker](../barrier/lean/Replay.lean) retains the duplicate, safety and transitive axiom checks. The [clean workflow](https://github.com/nazeeh111/open-mathematics/blob/49d2c4f4b1ba7dea938fa2b619d25d8b1b2f4a34/.github/workflows/verify-23.yml) [passed](https://github.com/nazeeh111/open-mathematics/actions/runs/52097352834). It requires exact regeneration of all ten JSON files, 62 named `Direct.Twin` theorems, 19 rejected changes to the new statements, and 305 expected rejections across the project. The kernel replay accepts only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. No `sorry` or new axiom is used.

## Prior work and review

The [COLT 2022 problem, Section 4](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4) specifies the monotone milestone. The [FOCS paper](https://arxiv.org/abs/2109.00637) gives the earlier almost-polynomial learner for general targets. [O'Donnell and Servedio](https://doi.org/10.1137/060669309) give a polynomial-time result for fixed error with a different output representation. [Wang's Theorem 1.1 and Appendix B](https://github.com/Lixiaoyiao/learning-theory-lean/blob/cb1a551860214020d9894b7d89ecf31aeef668ca/papers/09_cost_of_returning_decision_tree.pdf) give conditional hardness for unrestricted targets. The [audit](../prior/) identifies where signs enter the construction. The [mixed-depth calculation](../direct/code/mixed_depth.py) rules out a specific estimate used in [Theorem 1.1 of the product-spaces preprint](https://arxiv.org/pdf/2605.12983v2). It gives no lower bound against the stated learning goal.

The 26–27 December 2026 checks covered papers, public discussions, repositories, [OpenTCS](https://opentcs.cc/problems/properly-learning-decision-trees-in-polynomial-time/), the [existing source audit](../gate-rank/literature.md) and changes from the [branch inventory](../gate-rank/branches-27c.tsv). No prior solution of the full monotone milestone was verified. This search cannot establish absence or priority.

The paper uses the preceding results on [disjoint substitution](../hierarchies/substitution.pdf), [partial lists](../gate-rank/certificates.pdf), [subset search](../gate-rank/subsets.pdf), [locating relevant inputs](../gate-rank/sections.pdf), [weighted hitting sets](../gate-rank/histories.pdf) and [charging data requests](../two-data/simulations.pdf). All six project references were verified against their pinned versions.

Separate fresh-context internal AI reviews addressed the argument, code and final manuscript. They identified the need for the stronger inequality before the last action and the separate proof for a third position outside the purchased subset. The reviews also led to a check of actual executed paths, the nonzero cutoff example, the qualification about the earlier fee argument, the specification of the designated group in Theorem 2.2 and the reachable return test. The program checks were run separately from the reviews.

## Manuscript and credit

Use `python3 -B package_preprint.py` in this directory with pdfLaTeX, amsart, amssymb, hyperref and microtype. Two clean builds from the archived source gave identical PDF bytes with no warnings or bad boxes. All 26 pages were inspected visually. The PDF has 20 embedded fonts, 150 resolved internal links and 12 external destinations for 12 cited references.

| File | SHA-256 |
| --- | --- |
| [paths.tex](paths.tex) | `5f6beb9fb8d14f4ca1d128dc85b631d530ac709b781b3837c22f6c7ed5e9fa0b` |
| [paths.tar.gz](paths.tar.gz) | `e5706867d6719e4b9a9f2eae645ce28ffa97ff5b35dc6a23d4d0dccf1e1306b7` |
| [paths.pdf](paths.pdf) | `96698f65b56b4374934e597aeb253ab303363adc55beae516d19531bdde9b107` |

Nazeeh Abdul-Hadi selected the problem and directed the focus on a constructive monotone learner, verification and publication materials. Codex developed the mathematical arguments, programs, formal proofs and text. This preprint has not been externally refereed or submitted.
