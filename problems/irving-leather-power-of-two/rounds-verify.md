# Verification for full layers of even cycles

The sharp bound on sixteen couples is **195,472** in the following class. A complete rotation sequence, from the men's optimum to the women's optimum, can be arranged in layers covering every participant, with each rotation of even length. In particular the result applies to complementary-rank Latin profiles with even cycles between successive rounds. The proof includes an [even-cycle reduction](even-cycles.md) at arbitrary even order and a [finite calculation](rounds.md) on sixteen couples. The hypotheses are restrictions. A complete rotation sequence with an odd cycle or with no such layering is outside this result.

## Replaying the finite proof

Use C++17 with assertions enabled and Python 3.10 or later in this directory. No network, generated search inputs, numerical solvers or third-party Python packages are needed.

~~~sh
set -eu
c++ -std=c++17 -O3 -Wall -Wextra -Werror swap-rounds.cpp -o swap-rounds.local
./swap-rounds.local > swap-rounds.local.txt
./swap-rounds.local --audit > swap-audit.local.txt
cmp swap-rounds.local.txt swap-rounds.txt
cmp swap-audit.local.txt swap-audit.txt
python3 rounds-check.py > rounds-check.local.txt
cmp rounds-check.local.txt rounds-check.txt
python3 even-check.py > even-check.local.txt
cmp even-check.local.txt even-check.txt
~~~

The [primary run](swap-rounds.txt) bounds the nine coefficients after shifting the antichain variable by one. It takes 707,092 accepted extensions over all depths after the first two layers. The [audit](swap-audit.txt) uses ordinary counts, all 6,202 incoming maps at each state and direct summation over supersets. It takes 12,480,845 accepted extensions. The two [runs](swap-rounds.cpp) share the transition and state symmetry code. The numbers of raw states can differ before equivalent states are identified. All folded state counts, ordinary bounds and equality traces agree.

The [Python check](rounds-check.py) tests the original lower-bound instance. For each x = 0,…,15 the man x ranks x XOR t by increasing t and the woman x ranks x XOR t by decreasing t. It generates the assignments by successive choices of available swaps. It checks bijectivity, uniqueness and the absence of blocking pairs on every outcome against both complete strict lists. Its [output](rounds-check.txt) includes a digest of the sorted list of all 195,472 permutations, using sixteen zero-based bytes per permutation. It reconstructs the nine coefficients from the counts of maximal swaps and checks the central identifications in all 4! and 8! orders. It tests the two C++ tables against each other and the domination and equality claims against those tables. The upper bound requires the separate exhaustive argument.

The [cycle test](even-check.py) uses two histories in which choices of pairings matter. On eight couples an alternating eight-cycle precedes a saturated three-layer window on two quartets. Exactly 32 of 48 connected choices would violate the quartet budget without the prescribed coloring. On sixteen couples there are six layers inside two halves, with one eight-cycle and four swaps on each boundary. All 256 pairs of compatible boundary choices meet the half budgets with equality. The test enumerates the 7,680 maximal isolated runs of sizes two through eight and length at least two across these choices, retaining both complements. [Output](even-check.txt).

## Independent checks

A fresh Codex review of the finite argument separately constructed all 6,202 graphs. It kept both complementary four-sets, tested the full capacity inequality and used graph automorphisms on state and subset pairs. Direct polynomial summation over supersets with binomial factors reproduced all 126 coefficient entries and the 14 states on the equality trace up to relabeling. It also reproduced the count of 2,373,632 classes by counting fixed schedules, in agreement with the earlier [orbit calculation](dyadic-orbits.txt). A second independent review examined the Euler tour proof, including the correspondence of protected sets at the ends of a run and the two boundary examples. The scope statements now distinguish a complete rotation word from a prefix and give the parameter interval for substitution. A further fresh manuscript review reconstructed the matching and group reductions, checked the analytic tree alignment argument, reproduced both extension totals, and separately computed the first six polynomial rows. It compared the normal-subgroup criterion with the orderings of the five groups of order eight. For the dihedral group of order eight it found 128 maximizing orders, as against 384 predicted if the normality requirement is removed. The direct product of that group with a two-element group reproduced the full equality trace. The introduction now explicitly refers to exposed rotations. These checks are separate from external peer review.

## Lean 4

In the [pinned project](lean/README.md) with Lean 4.19.0 and the corresponding mathlib, run

~~~sh
set -eu
cd lean
lake env lean -j1 -DwarningAsError=true -o SmallCases.olean SmallCases.lean
lake env sh -c 'LEAN_PATH=.:$LEAN_PATH lean -j1 -DwarningAsError=true CommonRounds.lean'
lake env lean -j1 -DwarningAsError=true LayerTransfer.lean
lake env lean -j1 -DwarningAsError=true EvenLayer.lean
~~~

[CommonRounds.lean](lean/CommonRounds.lean) uses the complete rank-permutation model of [SmallCases.lean](lean/SmallCases.lean). It constructs the round bijections from complementary ranks and proves an equivalence between stable matchings and choices of one round per man whose successive threshold sets are unions of cycles. The inverse constructs the assignment, proves it bijective and rules out every blocking pair. The statement common_count gives equality of the two finite cardinalities for any n.

[LayerTransfer.lean](lean/LayerTransfer.lean) defines admissible lists of occupied subsets from a sequence of demand maps. It proves the weighted recurrence for these traces, its interpretation at weight one, monotonicity and propagation of equality. It derives the isolated-run inequality from injective partner visits and proves the exclusion rules and the shifted polynomial identity. [EvenLayer.lean](lean/EvenLayer.lean) proves the set-size criterion for nesting of protected sets, orientation of compatible cuts, the local reconnection rule, the minimum number of internal transfers for a pairing separating the smaller side, and the passage to the swap capacity. All reported dependencies are among propext, Classical.choice and Quot.sound. No admissions, native proof evaluation or problem-specific axioms are used.

The written proof connects the common-rank cuts to the vector transfer. It uses the general rotation theorem, interprets graphs as traces and ideals, constructs the compatible tours and classifies equality. These steps and the finite enumeration with its symmetry reductions have no end-to-end Lean verification here. The earlier [rank-sum project](rank-verify.md) supplies separate Lean results about the injection from stable families.

## Attribution and status

Nazeeh Abdul-Hadi selected the problem, directed the order-eight investigation and continuation toward the full conjecture, and specified the requirements for independent checks, formal verification and publication. OpenAI Codex developed the layered calculation and the even-cycle reduction, wrote the programs and formalizations, performed the replays and drafted the manuscript. The compatible Euler tour argument is due to [Kotzig](https://dml.cz/handle/10338.dmlcz/136066). The binary construction and the rotation representation are due to [Irving and Leather](https://doi.org/10.1137/0215048). [Thurber](https://doi.org/10.1016/S0012-365X(01)00194-7) records the extremal question.

The December 2026 check included the [formal target](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/Paper/IrvingLeatherStableMatchings.lean), [public reduction](https://github.com/lefttosolve2/open-math-agents/pull/18320), [upper-bound task](https://lefttosolve.com/p/IrvingLeather.irving_leather_pow_two.R2.H2), [order-four development](https://github.com/lefttosolve2/open-math-agents/pull/260509), [Latin sequence](https://oeis.org/A351413), [ORdős entry](https://ordos-problems.github.io/problems/max-stable-matchings.html), [Ghorbani and Mnich](https://arxiv.org/abs/2611.06494) and [Kawarabayashi, Wada and Yoneda](https://arxiv.org/abs/2611.06604). The [refutation of a conjunction](https://lefttosolve.com/p/oeis-a357271) concerns ten couples. It does not refute the assertion at sixteen. An unsupported [discussion comment](https://qedmarket.com/problems/1135?comment=6aaa4b67-13fb-4923-9d69-d3d633aeb746) asserting confirmation through k = 4 supplies no proof of the upper bound. Searches by the count, the restricted family and the general conjecture located no prior proof of this theorem or the unrestricted all-power statement. No priority claim follows from a negative search.
