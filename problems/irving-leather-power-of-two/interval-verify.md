# Verification of the interval bounds

**What is proved.** All orders of the translations of a finite abelian group of size 2^k have at most a_k stable matchings. Equality requires the elementary abelian group and precisely the orders given by a complete flag. There are 2,688 such orders on the fixed group at eight, counting every initial translation. For abelian groups of intermediate orders there is a geometric interpolation bound. These assertions concern a specified class of Latin profiles.

The [coefficientwise comparison](intervals.md) works for full layers with power-of-two component sizes. The [participation bound](idle-intervals.md) allows idle actors at every layer. It gives a_k E/n² at x=1 for n=2^k with E distinct partnerships. The [all-order argument](all-orders.md) permits arbitrary component sizes with full layers and 1≤x≤√3. Each result requires complete reach on **every** interval. The proofs are analytic. None uses the order-eight search.

## Reproduction

Run from this directory using Python 3.10 or later, with assertions enabled.

~~~sh
set -eu
python3 intervals.py > translations.local.txt
cmp translations.txt translations.local.txt
python3 interval-audit.py > interleavings.local.txt
cmp interleavings.txt interleavings.local.txt
~~~

The [translation check](intervals.py) recovers the antichain polynomial at powers through 32 by explicitly building the event order. It also exhausts the orders starting at zero for each abelian group of order two, four or eight, using separate tests for the interval and flag properties. Translation of the women removes the restriction on the starting element. Among the 5,040 orders at eight in each group it gives maxima 128, 232 and 268 for the cyclic group, C₄ × C₂ and the binary space. [Output](translations.txt).

The [second check](interval-audit.py) enumerates every admissible layered history at order four with the initial matching fixed and no empty layers. It checks the participation inequality and expanding-prefix increments after substituting x=1+y and comparing coefficients. In 274 histories and 465 prefix tests the comparisons pass, with six cases of full equality. In an eight-couple control it interleaves the three layers of two hierarchical four-couple histories before a fixed crossing. Three of 63 interleavings pass the interval checks on that side. All nine choices on both sides attain equality. There are 1,530 checks of the incremental bound, including reversals. [Output](interleavings.txt).

For the obstruction, the word a,b,a,c,a,b,a has a,b given by XOR with 1,2 and c=(04)(16)(25)(37). Tracing from zero through all seven layers reaches everyone. Tracing through only layers three and four reaches four men in a connected component of eight. The full schedule gives 250. Its middle two layers have polynomial 1+8x+20x²+16x³+2x⁴. An antichain meeting both layers need not lie in any disconnected subinterval.

## Lean 4

[IntervalShape.lean](lean/IntervalShape.lean) is for the existing mathlib and Lean 4.19.0 project. From the lean directory run

~~~sh
lake env lean -DwarningAsError=true IntervalShape.lean
~~~

The Lean proof checks the chord identity, the arithmetic step in the recurrence, growth of a product with unequal factors and the scalar comparison after summing increments from a largest window. The five axiom audits list only propext, Classical.choice and Quot.sound. No proof is admitted, and there is no problem-specific axiom. The partition into intervals, induction on the number of participants, interpolation, equality characterization and application to stable matchings are proved in writing.

## Independent checks and attribution

Three fresh Codex reviews used frozen snapshots, with separate checks of the full-layer argument, the idle case and the interpolation. The reviewers reconstructed the proofs and tested the following consequences.

* At eight, ordering the binary vectors modulo affine changes gives 30 orbits. Testing all 40,320 bijections for a representative of each gives 214, 232, 250 and 268 stable matchings in 10, 12, 6 and 2 orbits, respectively. The flag result agrees with the two maximizing orbits.
* A separate implementation reproduced the idle-layer and interleaving tests. It also checked a full cycle flanked by single swaps. The proof treats connected two-matching intervals separately and uses the common events of an overlap to recover its subtrees.
* Direct enumeration agreed with the event count in 1,372 full profiles through size five in the review. The reviewer also checked 96,600 translation orders starting at zero for groups of orders six through nine. Interpolation was checked numerically at 65 weights. The proof uses exact inequalities, with non-strict monotonicity at the fixed point.

Nazeeh Abdul-Hadi selected the conjecture, set the unrestricted order-eight target and the requirement to extract a general argument, and directed the verification and publication work. OpenAI Codex developed the interval arguments, wrote and tested the programs and Lean lemmas, and prepared the manuscript. The independent checks are machine-assisted reviews. External peer review remains outstanding.

The December 2026 status review included [Benjamin, Converse and Krieger](https://scholarship.claremont.edu/hmc_fac_pub/87/), [the Latin maximum sequence](https://oeis.org/A351413), [Irving and Leather](https://doi.org/10.1137/0215048), [Thurber](https://doi.org/10.1016/S0012-365X(01)00194-7), [Ghorbani and Mnich](https://arxiv.org/abs/2611.06494), [Kawarabayashi, Wada and Yoneda](https://arxiv.org/abs/2611.06604), the [formal problem](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Paper/IrvingLeatherStableMatchings.lean) and [public proof steps](https://lefttosolve.com/p/IrvingLeather.irving_leather_pow_two). Searches of papers, proof discussions and public repositories found no prior all-order translation upper bound of this form or resolution of the general conjecture. This is a scoped search, with no claim of priority.
