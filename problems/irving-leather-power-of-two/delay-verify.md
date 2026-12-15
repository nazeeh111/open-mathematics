# An unrestricted exponential bound

The count for n couples with complete strict preferences is less than 2.614^n. This holds at every positive integer n. At n = 16 the degree-dependent estimate gives **195,472 ≤ M(16) ≤ 1,032,648** after using the known lower construction. Neither the general bound nor the two-direction criterion proves an equality at sixteen.

## What the proof uses

[The two-direction proof](two-way.md) starts from the degree potential, first groups and branch test of [Ghorbani and Mnich, Sections 4–6](https://arxiv.org/html/2611.06494v1). The support estimate counts opposite-sex labels that have already reached a person’s causal past when the corresponding partnership has yet to form. At the meeting the two entry indices sum to at most the support size. A child of a second-change participant can spend two terms from the other time direction. These terms are available even when the degrees of the two people differ greatly.

[The one-direction calculation](delay.md) also gives a valid branch at a first event in the prescribed direction, with base 2.648. It uses a different set of weights. The appendix of the paper uses a shorter payment argument for this case. Neither proof assumes a common ranking structure, synchronized exchanges, saturation or a width bound.

## Arithmetic and original-profile replay

Run in this directory with Python 3.10 or later, with assertions enabled. No third-party modules are needed.

~~~sh
set -eu
python3 two-way-check.py > two-way-run.local.txt
cmp two-way-result.txt two-way-run.local.txt
python3 delay-check.py > delay-run.local.txt
cmp delay-result.txt delay-run.local.txt
python3 meeting-replay.py > meeting-run.local.txt
cmp meeting-replay.txt meeting-run.local.txt
~~~

The [main checker](two-way-check.py) reads [28 prefix rows and the tail constant](two-way-weights.txt). It verifies the linear and logarithmic tests with integers and fractions. Downward rounding is applied to a positive Taylor series. The sign of the remainder gives a separate lower bound for the negative argument. The [result](two-way-result.txt) includes 1,943 support comparisons and 2,565 paired logarithmic comparisons. The finite-size bounds use a lower polynomial for the reciprocal before exponentiation and may be conservative. No rounding is used to pass to an infinite family of degrees. That step is proved analytically.

The [one-direction checker](delay-check.py) reads a [24-row prefix and tail constant](delay-weights.txt). It includes 110 additional comparisons with child degree one in the [2,364 paired tests](delay-result.txt). The appendix needs only the 2,254 comparisons with child degree at least two. The constants used to find the weights were optimized numerically and then rounded. The tests require neither the optimizer nor any optimality assumption.

[The history replay](meeting-replay.py) independently forms the stable family by testing every bijection for blocking pairs on all strict profiles through order three. It reconstructs the events from the entry sets and checks the injection and both sets of degrees. It then tests all 1,876 histories through four couples from fixed initial assignments, allowing arbitrary single cycles, legal stopping points and both orientations. For every nonempty history it checks the two entry indices, the two payments per partnership, the exact support sum against actual future deletions, and the existence of the required branches. It also counts 268 and 195,472 ideals of the two binary histories and exercises an asymmetric example with two exceptional children. [Recorded output](meeting-replay.txt). These are checks of the proof on concrete inputs. They do not enumerate all profiles on four, eight or sixteen couples.

## Lean 4

Run the first file in the [Lean 4.19.0 project](lean/README.md) with its pinned mathlib. The other two use only Std and Lean 4.33.1, as in the existing Marked directory.

~~~sh
set -eu
cd lean
lake env lean -j1 -DwarningAsError=true Meeting.lean
cd Marked
lean +leanprover/lean4:v4.33.1 -j1 -s 65536 -DwarningAsError=true TwoWay.lean
lean +leanprover/lean4:v4.33.1 -j1 -s 65536 -DwarningAsError=true DelayTable.lean
~~~

[Meeting.lean](lean/Meeting.lean) takes a sequence of permutations beginning at the identity. Each transition is treated as one event, with a support obtained by uniting the earlier supports of its movers. The theorem meeting_time bounds the sum of the two counts of distinct partners before the other label enters the respective supports. It even allows returns because it counts distinct partners. No return is used in the paper to convert these counts into indices of changes. The axiom reports list only propext, Classical.choice and Quot.sound.

[TwoWay.lean](lean/Marked/TwoWay.lean) and [DelayTable.lean](lean/Marked/DelayTable.lean) embed the respective tables and use kernel reduction. A common denominator clears all divisions in the tested weights. The exponential bound uses the degree-eight polynomial at 1/256 of the argument followed by eight squarings, rounding down at each step. The printed dependencies of the six and seven final checks, respectively, contain only propext. The degree-nine illustration of the deficit in the paper is checked separately by Python. None of these files uses an admission, native evaluation as a proof rule, or an unproved problem-specific assumption.

The [earlier Lean work](rank-verify.md#lean-4) verifies a stable-family injection into ideals of the labels. The realization as a word of individual cycles, analytic bounds on real functions, accounting in the two time directions, extensions to infinite tails and extremal induction are written mathematics. No end-to-end Lean proof of the 2.614 bound or of the all-power equality is claimed.

## Independent audit

Separate fresh Codex reviews received frozen snapshots of the one-direction argument, its numerical proof, the two-direction proof and finally the manuscript. These reviews caught ambiguous language about singleton groups and a reused weight symbol. Both were corrected. An independent replay used alternating Taylor bounds and outward squaring for the first certificate. Another used rational enclosures of exponential functions obtained from powers of 1 ± t/m, with m = 2^208, for the second. The latter reported a tightest transformed margin above 4.6 × 10^−13 at (110,28), and an exponential base between 2.61380162571480647603 and 2.61380162571480647604. The main proof relies on the exact inequalities in the submitted tables.

The audits also tested all strict profiles through order three, 1,872 nonempty histories through order four, and sampled histories and asymmetric examples beyond the prefix tables. The manuscript audit compared all 52 rows with the two Lean files and the plain-text tables and replayed both rounding procedures. It identified a distinction between the numerical example and the finite tests needed for the theorems. The paper now states that distinction. External peer review remains outstanding.

## Attribution and related work

Nazeeh Abdul-Hadi selected the problem, directed the unrestricted order-eight investigation and the continuing search for a general proof, and specified the audit, formalization and publication requirements. OpenAI Codex developed the meeting-time and reverse accounting arguments, found and tested the weights, produced the code and Lean files, and drafted the paper. The prior degree potential, first-event comparison and exceptional-swap analysis are due to [Ghorbani and Mnich](https://arxiv.org/abs/2611.06494). Related use of cones and supports appears in [Kawarabayashi, Wada and Yoneda](https://arxiv.org/abs/2611.06604).

A December 2026 search checked these papers, [the earlier entropy estimate](https://arxiv.org/abs/2011.00915v2), [the formal target](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Paper/IrvingLeatherStableMatchings.lean), [the public reduction](https://github.com/lefttosolve2/open-math-agents/pull/18320), [the upper-bound task](https://lefttosolve.com/p/IrvingLeather.irving_leather_pow_two.R2.H2) and searches for improved general upper bounds. No prior derivation of this estimate or resolution of the general equality was located. The checks establish neither priority nor absence of unindexed work.
