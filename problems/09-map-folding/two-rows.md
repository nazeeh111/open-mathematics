# Reading the two-row proof

[Paper](two-rows.pdf) · [LaTeX](two-rows.tex) · [Source package](two-rows-arxiv.tar.gz) · [Morgan, Chapter 4](https://erikdemaine.org/theses/tmorgan.pdf#page=31) · [Appendix A](https://erikdemaine.org/theses/tmorgan.pdf#page=55) · [Joint kernel replay](joint-replay.md)

Erik Demaine and Tom Morgan gave a polynomial algorithm for two rows. Our formalization starts with the same physical question. Can the cells be put in one order so that every crease points the right way and no two hinges on one page cross?

Both heights use [the same input convention](lean/HeightLanguage.lean). Read the cells in row order, taking the east crease before the south crease whenever present. A mountain is 0 and a valley is 1. The input has $3n-2$ bits at height two and $5n-3$ at height three.

| Question | Answer checked in Lean |
| --- | --- |
| Does the interval test run in polynomial time on the crease bits? | Yes. [`Morgan.Boundary.clock`](lean/BoundaryTarget.lean) is a deterministic one-tape bound. |
| Does every accepted word fold? | Yes. [`Morgan.Packed.sound`](lean/WordSound.lean) gives a common order of the physical cells. |
| Does every foldable word pass the test? | This is the remaining implication. [`Morgan.Packed.missed`](lean/ResidualCore.lean) restricts the form of a possible failure. |
| What happens at height three? | [`ThreeRows.Rectangles.three_classification`](lean/HeightLanguage.lean) proves NP-completeness in the same machine model. |

## From a table entry to a folded stack

The [parser](lean/BoundaryParser.lean) checks the length and the local crease parities, then tries cuts of the doubled boundary. An entry records a pair of positions and a signed count of unmatched rays. The [compiler](lean/ChartSyntax.lean) evaluates these tests on the input bits. The clock bounds this decision procedure. Morgan's $O(n^9)$ analysis concerns the original algorithm. We do not claim this exponent for the compiled machine.

A derivation mentions the same physical event on different sides of the paper. The soundness proof assigns its occurrences a common time. At each time it changes a list of gaps between layers, then realizes the changes by inserting ranks. [CompassSound](lean/CompassSound.lean) and [WordSound](lean/WordSound.lean) finish the construction for the actual binary word.

## Starting from a folded stack

Draw the two cell ranks of each column as the ends of an interval. Consecutive intervals either nest or lie apart. Nesting changes a height, while disjoint intervals give a marked step. A *weave* pairs some of these steps without alternating endpoints. [ExactSupport](lean/ExactSupport.lean) shows which steps must be paired. A proof that all the reduced paths admit such matchings would finish the converse.

Two tests on a proposed deletion are easy to confuse. The removed steps need a matching, and the newly joined columns must still fit the order of the other hinges. In the ten-column example of [counterexamples.py](boundary/counterexamples.py), steps 5 and 7 can be matched. But joining the top ranks 14 and 9 crosses the old hinge with ranks 7 and 10 on the same page.

The [cut tree](lean/CutTree.lean) follows the relevant signed counts across one given order. The [first and last uses of an edge](lean/FirstCut.lean) locate candidate deletions. The [278-column example](boundary/wide_example.py) explains why a search confined to the lowest branches is insufficient. The tree for one order does not bound how many orders a recognizer might need to consider.

## Why an interval may need help from outside

In the [24-column example](boundary/windows.py), step 4 is the first step of an interval ending at step 18. It needs a partner one level higher. No step in the interval reaches that level. In the complete order, step 2 pairs with step 4. Cutting off a piece can destroy the only available match.

What if a partner has the right height? Each straight step contributes a sign called its *charge*. The charges strictly inside a pair must add to zero. In the 36-column example, step 9 has two candidates at the right height. The intervening charges sum to 1 for step 30 and 2 for step 31. The full order pairs step 9 with step 7 instead.

[TwoRuns](lean/TwoRuns.lean) compares two stretches of consecutive columns in the layer order. [WindowAlternative](lean/WindowAlternative.lean) uses this comparison to prove that removing the ends of a certain kind of interval preserves a condition on the interior cuts. The two examples explain why that condition alone cannot certify a matching. Both whole maps fold and both pass the interval test.

## Finding the first split

Draw the straight steps in a circle, keeping their original order. A cut is *available* when the signed counts along the layers agree after subtracting one for every step already passed. A segment closes if its changes in those counts cancel by erasing zero changes and neighboring inverse changes. This is stronger than requiring their sum to be zero. Cancellation records a pairing without crossings.

[FirstDivision](lean/FirstDivision.lean) proves that every full core with more than two straight steps has an available cut giving at least two closed pieces. Here is the argument in brief.

1. Suppose every available start gives a single piece. Its first and last steps have opposite changes. Two consecutive available gaps would split off a pair.
2. Take a step beside an available gap. It must have an enclosing step. Otherwise it is either silent or has available gaps on both sides.
3. Choose such a step with the largest sum of arm lengths. The two arms are the column intervals before and after the step. [FlatArms](lean/FlatArms.lean) and [FullAscent](lean/FullAscent.lean) show that its enclosing step must also be beside an available gap. Its arms are strictly larger, a contradiction.

On 24 columns the first split starts at step 14 and isolates $(10,12)$. Step 2 becomes available in the larger piece. Starting there gives $(2,4)$ and frees step 4 from the earlier interval. The drawing in Section 17 of the [paper](two-rows.pdf) follows every piece.

The argument uses the original enclosing steps. After restriction some of them are gone. [The obstruction theorem](lean/FirstDivision.lean) says where a proof of completeness could still fail. Either a smaller list admits no split or a final mixed pair has nonzero interior charge. The [division checker](boundary/divisions.py) tests every available splitting cut on nine orders. It also shows why combining several pieces before changing the cut is risky. On 32 columns this leaves a pair with interior charge $-2$.

A second approach tries to fix the cut once. [CutObstruction](lean/CutObstruction.lean) and [CutConflict](lean/CutConflict.lean) narrow down the relevant steps. In the [136-column example](boundary/closure.py), every fixed cut fails the proposed rule at step 93. Its three negative children cannot supply a valid partner. Pairing it with step 91 farther down the same branch works. The full order, all 136 tests, and a 57-pair weave are checked separately.

## When can a whole block become one turn?

In the ten-column example, columns 2 and 7 have rank intervals $[6,9]$ and $[7,8]$. Delete columns 3 through 6. The new top hinge joins ranks 9 and 8. The bottom hinge joins 6 and 7. Both join consecutive ranks, so no old hinge can cross them. The paper follows this example from the three pages of arches through the signed counts to the replacement.

[InteriorCuts](lean/InteriorCuts.lean) gives at least two interior starting cuts unless some straight step has just one strict descendant. The [18-column example](boundary/starts.py) attains the bound. Each of its two returns starts at a positive step and ends at a negative one. Restricting attention to pairs of leaves misses both returns.

[TurnCriterion](lean/TurnCriterion.lean) tests which surviving hinges would prevent a direct join when the positive step has a unique negative child. [MixedReturn](lean/MixedReturn.lean) shows how a valid join lets us put a matching back. In any shortest failure, [ExposedTurn](lean/ExposedTurn.lean) proves that an exposed pair of this kind must have another branch obstructing the join. We have yet to prove that some reduction always applies.

## Check one assignment

```sh
python3 -B boundary/interval.py 1110101111010
python3 -B boundary/interval.py 0000010001001
```

The first word is the ENWS example. The interval test succeeds at cut 7. [ENWSTrace](lean/ENWSTrace.lean) checks a derivation on the physical input and [ENWS](lean/ENWS.lean) verifies an explicit order. The second word fails the interval test, and [MorganFailure](lean/MorganFailure.lean) also proves directly that it has no folding order. The [certificate generator](boundary/certificate.py) converts successful interval derivations into Lean proofs. The [136-column proof](lean/LargeInput.lean) starts with the 406 bits of the larger example and uses 234 rule applications. The [joint replay instructions](joint-replay.md) reproduce it and include a deliberately corrupted five-column example.

## Reproduce

Run from this problem directory with Lean 4.19.0, leanc, a C compiler and Python 3.10 or newer. The source package contains the same scripts in `anc/`. Use a fresh output directory.

```sh
unset GRID_BUILD
sh verify-two-rows.sh .verification/morgan
python3 -B boundary/counterexamples.py
python3 -B boundary/windows.py
python3 -B boundary/chain_example.py
python3 -B boundary/wide_example.py
python3 -B boundary/returns.py
python3 -B boundary/closure.py
python3 -B boundary/divisions.py
python3 -B boundary/starts.py
```

The shell script runs [the census](check_two_rows.py), regenerates the three-row certificates and checks their LRAT proofs. It then builds the Lean sources and replays the logical declarations together. No external Lean package is required. To reuse a prior build of `verify-grid.sh`, set `GRID_BUILD` to its absolute path. Omit that setting for a clean check.

### Differential checks

From the problem directory, use a C++17 compiler and Python 3.10 or newer.

```sh
sh boundary/check.sh .verification/physical 11
```

[Physical insertion](boundary/physical.cpp) enumerates every uncrossed order with the first seam valley and writes each realizable sequence of minority directions once. [The interval evaluator](boundary/fast.cpp) uses a bit mask of signed balances. It compares decisions on all compass words against the order enumeration, including words missing from its output. The default limit is eight. The command above extends to eleven. The two Python checks through width seven use [a direct interval calculation](boundary/flat.py) and [a sweep of ordered active runs](boundary/sweep.py). The sweep stores an unbounded list and serves only as a small-instance oracle. Each test concerns specific implementations. It does not prove equivalence on all widths.

To sample the actual Lean address, enabling and incidence expressions after a kernel build, use the following commands. Disabled alternatives have no effect and the checker ignores their child bits.

```sh
d="$PWD/.verification/morgan"
python3 -B boundary/queries.py > "$d/questions"
LEAN_PATH="$d/additions:$d/base" lean -j1 --run lean/BoundaryQueries.lean < "$d/questions" > "$d/answers"
python3 -B boundary/queries.py "$d/answers"
```

If reusing a base build, substitute the absolute path of that build for `$d/base`. The expressions query the polynomially sized chart without materializing every row. The Python programs evaluate the same intended recurrence by different means. The Lean polynomial bound concerns the one-tape evaluation specified in the formal development.

## Earlier components and the thesis

* [MorganTunnels](lean/MorganTunnels.lean) derives the adjacent interval constraints from the two physical matching pages involved at one vertex. [MorganFailure](lean/MorganFailure.lean) rejects the 13-bit example in the note using six forbidden alternations. Its conclusion quantifies over unrestricted physical orders.
* [MorganRays](lean/MorganRays.lean) proves `greedy` for arbitrary signed boundary differences and arbitrary lists of north and south rays. `Gaps` specifies a factorization of the lower list. The proof includes a decomposition into skips and matches and an exchange argument.
* [MorganChart](lean/MorganChart.lean) proves that simultaneous marking stabilizes in at most the number of ports, even on a cyclic grammar. [MorganPorts](lean/MorganPorts.lean) specializes it to edge and leaf tests. [MorganRegions](lean/MorganRegions.lean) supplies a different front end to the same engine, testing event lists and the ray spans. The input contains the alternatives. Both theorems concern finite derivations.
* [MorganUsage](lean/MorganUsage.lean) additionally checks that all child event lists plus the events used at the current step give exactly the prescribed multiset. It proves strict decrease for a nonempty contribution and inheritance of uniqueness. This excludes duplicate or omitted events when the root target lists each event once. It cannot determine which events are geometrically visible.
* [MorganCases](lean/MorganCases.lean) contains small regression tests. [The independent census](check_two_rows.py) compares insertion with permutation enumeration through width four and enumerates all uncrossed orders through width six by insertion. It compares a Python version of the ray scan with exhaustive placements. The Lean theorem covers all list lengths.

### Machine interface

[AdaptiveTable](lean/AdaptiveTable.lean) reuses the auxiliary tape track for earlier table entries. The proof constructs a deterministic, polynomially clocked one-tape machine and proves stationarity by the deadline. [UniformChart](lean/UniformChart.lean) proves `Morgan.Uniform.one_tape` for systems with fixed bounded programs computing port and slot counts, edge tests and child incidence. All four programs have to work uniformly in the input. The proof uses polynomially many previous-bit queries, including negative tests for a missing child. The result holds even for cyclic tables.

[ExplicitChart](lean/ExplicitChart.lean) instantiates those programs on binary tables. Its input is an encoded table. [ChartWord](lean/ChartWord.lean) and [ChartEquivalence](lean/ChartEquivalence.lean) implement serialization and prove both directions of the equivalence with supplied region derivations. The cost of producing those regions from a physical map is outside this theorem.

[TunnelDiagram](lean/TunnelDiagram.lean) proves `ThreeRows.Rectangles.Tunnels.equivalence` in both directions. These diagrams are ordered pairs of endpoints with nonalternation constraints. They still retain the global order. They are distinct from the geometric ray diagrams of Chapter 2.

### A width-five example

The minority-edge sequence ENWS with first seam valley folds. [ENWS.lean](lean/ENWS.lean) checks the four tuples and all physical comparisons against `atHeight 2`. For the input `1110101111010` the top-row ranks are 4, 3, 5, 0, 9 and the bottom-row ranks are 1, 2, 6, 7, 8. The [thesis, pp. 20–21](https://erikdemaine.org/theses/tmorgan.pdf#page=20) describes this word as nonfoldable. The independent physical enumeration finds exactly one order with the first seam valley. The ray layout in the note is a written check. This discrepancy concerns the example. It gives no counterexample to polynomial recognition.

### Reading the pseudocode

1. In equation (4.1) on page 34, a disjunction can allow a failed edge test at a branching vertex. The proof on page 35 requires the edge test together with the child solutions. We use that conjunction and a distinct leaf case. A singleton can be supplied as a root with no children.
2. In Algorithm 2 on page 55, the cursor must advance after a match. The final upper symbol must match as well, although the index range in (A.1) ends early. At zero boundary differences the scan accepts N/N and rejects NN/NS. These are tests of the pseudocode. They do not refute the theorem.

## Attribution and scope

Nazeeh Abdul-Hadi directed the investigation, selected the joint input and machine model and requested the independent comparisons with the original certificates. The two-row algorithm is due to Demaine and Morgan. The new interval formulation, proofs and experiments were developed with OpenAI Codex. Lean checks the stated formal results. The finite tests and the analysis of the thesis examples have separate evidence above.
