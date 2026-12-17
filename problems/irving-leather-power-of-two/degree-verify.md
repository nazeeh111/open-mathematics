# Four stable partners per person

This result is for **complete strict preferences of arbitrary order**. The restriction is that each person's number of stable partners, on both sides, is at most four. It gives an upper bound of 10⁽ⁿ⁄⁴⁾, attained when 4 divides n, and the sharper product of factors for the individual list sizes. In a rotation history it bounds the antichain polynomial at every real x ≥ 1. It classifies equality for histories and gives a bound after each doubling. There is no inference to an unrestricted maximum at sixteen or higher powers.

## Exact calculations

From this folder use Python 3.10 or later, with assertions enabled, and C++17.

~~~sh
set -eu
python3 degree-check.py > degree-check.local.txt
cmp degree-check.txt degree-check.local.txt
c++ -O3 -std=c++17 -Wall -Wextra -Werror profiles-direct.cpp -o profiles-direct.local
./profiles-direct.local > profiles-direct.local.txt
cmp profiles-direct.txt profiles-direct.local.txt
~~~

[The arithmetic program](degree-check.py) uses integer and rational operations. The first 21 rows of [the result](degree-check.txt) report the number of retained intervals, greatest depth and largest rounded upper bound in hundred-millionths. The branching tests cover [0,1] with 264 intervals in total, including the endpoint for unbounded weight by continuity. The code expands the polynomials for the remaining tests over the rationals, checks the signs of every coefficient, and checks the two endpoints of the bounded substitution. It distinguishes the shared-variable identity and the single-variable comparison with equality at weight one.

[The direct preference checker](profiles-direct.cpp) constructs complete strict rankings for the three kinds of blocks in the equality statement. It examines every bijection on two and four couples, tests blocks directly and records each realized partner. It checks that the sets of stable partners are precisely the prescribed sets. The counts are 2, 7 and 10. The same file tests the larger XOR rankings at eight and sixteen and all 384 normalized binary histories at eight. At sixteen it assigns men successively, dropping a partial assignment only when two already assigned couples give a blocking pair. Such a block persists in every completion. It finds exactly 195,472 stable assignments after 2,948,653 recursive calls. [Reference output](profiles-direct.txt).

## Separate review and scope

A fresh Codex reviewer without the earlier conversation checked the unweighted list bound. It enumerated 1,859 and 570,571 chronological histories from a fixed assignment on four and five couples under the degree restriction. In the four-couple cases the stable count from the complete rankings agreed with the number of ideals. A different fresh reviewer reconstructed the weighted argument, computed rational bounds on all 256 equal subintervals for each of the 21 tests, and used interpolation to verify the 18 polynomial sign tests. Its maximum normalized integer ceiling divided by 100,000,000 was 0.99611263. The adaptive subdivision uses larger cells in some places and gives different ceilings. On normalizing the first event up to relabeling, the reviewer examined 289 four-couple and 41,012 five-couple histories. These examples included 216 instances of the joint decision case. It checked two choices of lifting for the 289 smaller histories.

The review identified a missing argument for exact attainment after doubling. The revised paper proves that the chronological assignments give a saturated chain between the optima for any history with chronological and reverse rankings. Each step is supported on a single alternating cycle and the changed men have consecutive partners. The rotation theorem then gives the requisite upper bound. The earlier four-couple examples and the numerical checks also appear in the paper. These reviews and the computational tests are project checks. No external referee report is asserted.

## Lean 4

Use the standalone Lean 4.33.1 executable, overriding the parent version selection. No mathlib checkout or generated input file is required.

~~~sh
set -eu
cd lean/Marked
lean +leanprover/lean4:v4.33.1 -j1 -s 65536 -DwarningAsError=true FourTests.lean
lean +leanprover/lean4:v4.33.1 -j1 -s 65536 -DwarningAsError=true FlagTests.lean
~~~

[FourTests.lean](lean/Marked/FourTests.lean) specifies the 21 rows as lists of multiplicities, star indicators and signed exponents. The embedded interval endpoints and term ceilings are witnesses. For each cell the kernel checks its order, membership in the mesh, the nonnegative power of the mesh variable, positivity of each resulting denominator, the eighth-power inequalities after clearing denominators, and the strict total comparison. The theorem `covers` proves that a successful traversal covers every elementary interval. The row check `verified` depends only on `propext`. The coverage lemma uses the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

[FlagTests.lean](lean/Marked/FlagTests.lean) separately constructs the coefficient lists by convolution of integers with one common denominator per polynomial. It checks the shared identity, the mixed and single-variable comparisons, the four families of unary tests and the upper estimate on the square root in the long path case. Homogenization verifies the bounded interval including its right endpoint. All five reported theorems depend only on `propext`. Both files use kernel reduction, with no admissions, native proof evaluation or added axioms.

These files check the stated numerical predicates. The analytic reduction to endpoint tests, the interpretation of the coefficient operations, the branch case analysis, the tensor and norm argument, the equality proof and the general rotation correspondence remain written mathematics. This is partial formal verification.

## Sources, credit and status

Nazeeh Abdul-Hadi selected the question, directed the order-eight investigation and continuation to all powers, and required independent checks, formalization and publication-quality manuscripts. OpenAI Codex developed the weighted four-partner argument, programmed and ran the computations, wrote the Lean files, conducted separate reviews and prepared the manuscript. The branch potential by stable list size builds on [Ghorbani and Mnich](https://arxiv.org/abs/2611.06494). The rotation theorem and the binary examples are due to [Irving and Leather](https://doi.org/10.1137/0215048). The doubling identity appears in the earlier [antichain paper](weighted/paper.pdf).

Searches in December 2026 by the extremal question, list size, stable degree and weighted bound included the two [November](https://arxiv.org/abs/2611.06604) [upper bounds](https://arxiv.org/abs/2611.06494), the [formal target](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/Paper/IrvingLeatherStableMatchings.lean), [public reduction](https://github.com/lefttosolve2/open-math-agents/pull/18320), [upper task](https://lefttosolve.com/p/IrvingLeather.irving_leather_pow_two.R2.H2) and [order-four development](https://github.com/lefttosolve2/open-math-agents/pull/260509). We located no earlier proof of the sharp four-partner inequality or the full conjecture. This search does not establish priority.
