# A proof for eight couples by changes of cut

The [proof by changes of cut](changes/paper.pdf) applies to complete strict rankings on both sides. It gives **M(8) = 268** and six maximizing classes up to separate changes of names on each side. The new argument uses no large history enumeration. In particular, none of the earlier width, rank, side or survival tables is an input.

For the antichain polynomial of the shared-men order expanded at one, the five coefficient bounds are **268, 656, 564, 200, 25**. The canonical order meets them simultaneously. The shifted inequality passes to all iterated doublings. It leaves arbitrary histories at order sixteen and higher outside that construction open.

## Where the upper bound comes from

Each event rearranges the partners in a single cycle of length at least two. It costs its length in changes of partner. The interval cost bound uses the rule that no partnership returns. A complete rotation sequence for any strict profile satisfies these requirements. Removing the extra rotation precedences gives an upper bound. The lower-bound rankings use earlier partners first for men and later partners first for women.

The proof separates two cases.

* With no antichain of four swaps, a cover by three chains suffices. Counting common incomparable events for consecutive pairs and triples gives at most 230 ideals. A six-event interval on four couples leaves only one possible extra exchange at either end on five couples. This supplies the saving at equality in the triple count.
* Otherwise start at the least four-swap cut and move along a saturated chain to the greatest one. Every cut on this chain partitions the men into four units. The proof keeps the six polynomials for nonempty antichains on two-unit supports. It accounts for choices using both sides by their exact complementary supports. The potential in the paper pays for these terms at advances of any size. A history of cost c has at most $16+21(c-8)/4$ ideals in this case. If a stable partnership is missing then $c\le55$, so at most 262 stable matchings are possible.

At equality the cost is 56, every advance changes two units and costs four, and the three successive groups of four advances give the binary histories. The proof covers histories of lower cost throughout. It neither assumes a Latin profile nor discards histories because one side of a cut still has unused partnerships.

## Small computations

Use Python 3.10 or later and C++17 with assertions enabled in the problem directory. No network or input cache is needed.

~~~sh
set -eu
python3 cut-potential.py > cut-potential.local.txt
cmp cut-potential.txt cut-potential.local.txt
c++ -std=c++17 -O3 -Wall -Wextra -Werror profiles-direct.cpp -o profiles-direct.local
./profiles-direct.local > profiles-direct.local.txt
cmp profiles-direct.txt profiles-direct.local.txt
python3 schedules/verify.py > eight-replay.local.json
cmp schedules/best.json eight-replay.local.json
~~~

The [first program](cut-potential.py) visits all 55 chronological two-unit words, computes antichains by explicit transitive closure, and tests their opposite-side compatibilities by actual partner labels. It compares the potential at all 176 vector shapes including the 77 chain vectors. It checks 8,968 mixed comparisons and 1,608 possible local updates, as well as every one of the 132 polynomial comparisons for the exterior and four-unit pieces. The [output](cut-potential.txt) reports the minimum of each coefficient of four times the difference after shifting. The enumeration includes scalar combinations that might have no simultaneous realization. It is an upper test. The paper also includes a direct derivation of the local list and of the potential comparisons.

[The preference calculation](profiles-direct.cpp) constructs both complete rankings for every choice in the equality description. The initial pairing and first layer are fixed by relabeling. There are six choices of the first two distinct pairings of the four units and 64 choices of crossing bijections. Each of the 384 distinct profiles has all 64 stable partnerships and exactly 268 stable matchings under direct blocking tests on all 40,320 bijections. The program checks 15,482,880 assignments in this part. It computes the orbits by explicitly testing each of the 384 permutations preserving the initial units. The [output](profiles-direct.txt) also includes the direct count for the XOR rankings at sixteen. There, only partial assignments that already contain a block between two assigned couples are pruned. This tests a lower bound. It says nothing about the upper bound on unrestricted profiles at sixteen.

The separate [eight-couple witness](schedules/best.json) gives both lists of rankings and every stable assignment for the XOR example. The [enumerator](schedules/verify.py) reproduces the whole file by a permutation test. The proof needs no excess witness, since an instance with 269 stable matchings is ruled out.

## Review and corrections

The new proof had two fresh Codex reviews using frozen inputs without the earlier discussion. The first reconstructed the unweighted argument, verified all the local words and opposite values, and checked all 384 attaining profiles against the original stability question. It caught a transcription error in an intermediate list. At 18 interior events the doubled ordinary margin for a four-unit change is 6. The replay now prints the complete list including this value. Its minimum is 2. A supplementary search of six-couple intervals in that review stopped after four million states. No bound relies on that partial test.

The second review reconstructed the shifted comparison and recomputed the local tables, all 132 piece bounds, profile counts and the six orbits. The latter had sizes 48, 48, 48, 48, 96 and 96 within the normalized set. It also tested the doubling identity on 87,968 lifts of 1,876 small histories. It identified two points in the proof that needed correction.

1. A four-cycle between two changed pairs can leave the final pairs of men identical to the old ones. For example, from identity take the exchange 04, the four swaps 01, 23, 45, 67, then the cycle (0,2,1,3) and finally the swaps 01, 23. A mixed pair of units can contain the men of two whole old marks. Reading backwards, however, reaching either old changed mark requires both new changed marks. Just one shared mark is available to a mixed pair. This proves the support assertion without a restriction on the pairs of men. The first test in the program reconstructs the counterexample, locates both cuts and verifies the backward supports.
2. The assertion forcing a longer cycle applies when the entire two-unit group is a chain of at least two events. A subchain of a larger group need not have this property. The manuscript now makes that condition explicit.

The reviews are separate project checks. They do not amount to external peer review or a formal proof of the original rotation theorem.

## Relation to the earlier search

The [earlier proof](marked-cut.md) takes an initial saturation bound, checks the reduction from 5,156 total-cost rows to 594 with additional caps, and includes a separate marked replay with all smaller costs allowed. That replay reduces its remaining cases to 59 strict comparisons. The [first weighted proof](weighted-verify.md) uses a stronger search with 63 comparisons. The programs share parts of their enumeration. The new argument uses the same cut concept and a weighted gluing identity but replaces all rank-dependent searches. Its small table starts from the two units themselves. This distinction matters when assessing the hold placed on the earlier computational claim in [the repository history](https://github.com/nazeeh111/open-mathematics/commit/a222b07cdcdd5b6ac6823842faa0529fba9ddc7f). Neither the superseded numerical argument nor the present proof carries a claim of outside certification.

## Lean 4

There are two Lean environments. The first command uses Lean 4.33.1 and only Std. The remaining commands use the pinned 4.19.0 project and its matching mathlib. Run after installing the project dependencies described in the [Lean index](lean/README.md).

~~~sh
set -eu
cd lean
lean +leanprover/lean4:v4.33.1 -j1 -s 65536 -DwarningAsError=true Marked/CutTests.lean
lake env lean -j1 -DwarningAsError=true CutInequality.lean
lake env lean -j1 -DwarningAsError=true -o SmallCases.olean SmallCases.lean
lake env sh -c 'LEAN_PATH=.:$LEAN_PATH lean -j1 -DwarningAsError=true -o RankSlots.olean RankSlots.lean'
lake env sh -c 'LEAN_PATH=.:$LEAN_PATH lean -j1 -DwarningAsError=true -o RankCode.olean RankCode.lean'
lake env sh -c 'LEAN_PATH=.:$LEAN_PATH lean -j1 -DwarningAsError=true -o IntervalBudget.olean IntervalBudget.lean'
lake env sh -c 'LEAN_PATH=.:$LEAN_PATH lean -j1 -s 65536 -DwarningAsError=true AntichainBudget.lean'
lake env sh -c 'LEAN_PATH=.:$LEAN_PATH lean -j1 -s 65536 -DwarningAsError=true -o Marked/Data.olean Marked/Data.lean'
lake env sh -c 'LEAN_PATH=.:$LEAN_PATH lean -j1 -s 65536 -DwarningAsError=true -o CommonRounds.olean CommonRounds.lean'
lake env sh -c 'LEAN_PATH=.:$LEAN_PATH lean -j1 -s 65536 -DwarningAsError=true -o XorSplit.olean XorSplit.lean'
lake env sh -c 'LEAN_PATH=.:$LEAN_PATH lean -j1 -s 65536 -DwarningAsError=true -o XorUpper.olean XorUpper.lean'
lake env sh -c 'LEAN_PATH=.:$LEAN_PATH lean -j1 -s 65536 -DwarningAsError=true -o EightRows.olean EightRows.lean'
lake env sh -c 'LEAN_PATH=.:$LEAN_PATH lean -j1 -s 65536 -DwarningAsError=true EightCertificate.lean'
~~~

[CutTests.lean](lean/Marked/CutTests.lean) generates its own 20 cycles on four men by fixing the least element and growing distinct tails. The kernel checks the 55 words, no available continuation at depth four, their group data, all opposite entries and the 132 shifted piece bounds. Its three printed dependencies are each limited to `propext`. Its inputs are definitions, integers and short tables in the source, with no generated word list.

[CutInequality.lean](lean/CutInequality.lean) proves the row identities, the savings for lists of consecutive links, the arithmetic of the unweighted width-three bound, the inequality for a mark link, the potential identity, scalar mixed bounds, and summation of the charges to 268 or 262. Its statements make the required numerical premises explicit. The paper derives them from the histories.

[IntervalBudget.lean](lean/IntervalBudget.lean) uses the strict permutation model, stable assignments, and their actual cut labels in [RankSlots.lean](lean/RankSlots.lean) and [RankCode.lean](lean/RankCode.lean). For any selection of those events containing the intermediate labels on each participating man's line, it proves that the total number of male changes is at most s(s−1) on s participating men. It assigns the participating women distinct first departing men and bounds each man's new partners. In particular, it proves the full event budget and the bound of 28 events at eight directly for arbitrary rank profiles. The mathlib files report only dependencies among `propext`, `Classical.choice` and `Quot.sound`.

[AntichainBudget.lean](lean/AntichainBudget.lean) encodes a stable assignment by the inclusion-minimal labels containing it and proves injectivity. For a set of labels convex on the men's lines and using at most s men, the link of a k-element antichain uses at most s−2k men. By counting incidence with its one-element extensions, the numbers of antichains satisfy (k+1) a(k+1) ≤ a(k) (s−2k)(s−2k−1)/2 for 2k < s. This gives at most 1+6+3 assignments on four couples. The Lean theorem `case_two` proves equality in the local strict-ranking model, using the ten checked bijections from SmallCases. The order-four value and its earlier formal verification are prior work.

[EightCertificate.lean](lean/EightCertificate.lean) gives `xor_exact` in the complete strict model. For the XOR example, [EightRows.lean](lean/EightRows.lean) tests 268 distinct rows and the bridge proves each one is a bijection without a blocking pair. Independently, [CommonRounds.lean](lean/CommonRounds.lean), [XorSplit.lean](lean/XorSplit.lean) and [XorUpper.lean](lean/XorUpper.lean) encode every stable assignment for that profile by one of 268 records. The theorem `eight_lower` proves the lower inequality for the maximum at exponent three. The axiom lists use only the standard `propext`, `Classical.choice` and `Quot.sound`.

The Lean files contain no admissions, native proof evaluation or problem-specific axioms. The order-eight witness also has an [earlier kernel check](lean/Marked/Check.lean) in a list model. There is no end-to-end Lean theorem for the unrestricted upper bound. In particular the passage to a sequence of single cycles, the interval counts from the chains, the combinatorial division at the cuts, the interpretation of the computed tables and the classification of equality rely on written proofs.

## Attribution and prior work

Nazeeh Abdul-Hadi selected the problem, directed the order-eight investigation and its continuation to the full conjecture, and specified the requirements for mathematical review, certificates, formal verification and preprints. OpenAI Codex derived the width-three argument and the cut potential, wrote the programs and Lean proofs, ran the checks and prepared the manuscript. The stable rotation representation and the lower-bound family are due to [Irving and Leather](https://doi.org/10.1137/0215048). [Thurber](https://doi.org/10.1016/S0012-365X(01)00194-7) records the conjecture. [Benjamin, Converse and Krieger](https://scholarship.claremont.edu/hmc_fac_pub/87/) studied Latin instances.

The December 2026 check included the [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/Paper/IrvingLeatherStableMatchings.lean), [public reduction](https://github.com/lefttosolve2/open-math-agents/pull/18320), [upper step](https://lefttosolve.com/p/IrvingLeather.irving_leather_pow_two.R2.H2), [order-four proof](https://github.com/lefttosolve2/open-math-agents/pull/260509), [Xiu on six](https://hexagonmath.org/2610.00262v2), the [Latin sequence](https://oeis.org/A351413), [Ghorbani and Mnich](https://arxiv.org/abs/2611.06494) and [Kawarabayashi, Wada and Yoneda](https://arxiv.org/abs/2611.06604). The [counterexample at ten](https://lefttosolve.com/p/oeis-a357271) and the [new examples at nine and eleven](https://hexagonmath.org/2612.00383v1) do not disprove the power-of-two conjecture. An [assertion of confirmation through k = 4](https://qedmarket.com/problems/1135?comment=6aaa4b67-13fb-4923-9d69-d3d633aeb746) came without an upper-bound proof. The initial search missed [Jamar Johnson’s November 30 proof of the unrestricted maximum at eight](https://github.com/alchemist2014/unrestricted-stable-matchings-8/blob/ccd0dd7662cf3cedb30f20b439616438bd6debb3/proof.md), revised December 2. Johnson has priority for the result at eight. The present proof uses a different inequality and determines all equality cases. I found Johnson’s work through [Tohid Atashbar’s references](https://github.com/tatashbar/cost-of-a-missing-stable-pair/blob/09cdbffff201fe9959c7af30f0f8e4e099321213/paper/cost_of_a_missing_stable_pair.tex). Neither paper asserts an unrestricted answer at sixteen. See the [prior-work audit](prior-work.md).
