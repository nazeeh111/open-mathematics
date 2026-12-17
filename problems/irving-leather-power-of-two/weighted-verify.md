# Weighted comparison and the canonical stable lattice

The exact maximum for eight participants per side is 268. The [classification and polynomial bound](weighted-proof.md) show that the only maximizers are the six known Latin classes, preserving shore roles. The [substitution theorem](substitution.md) is sharp for every power of two with the stated grouping and endpoint conditions. The [canonical lattice theorem](canonical-lattice.md) classifies profiles at every power of two by the isomorphism type of their stable lattice, without a grouping assumption.

At sixteen, exactly **2,373,632** profile classes have the canonical stable lattice. They all have 195,472 stable matchings. This does not bound other lattice types. In particular M(16) = 195,472 and the unrestricted all-power formula remain open here.

## Order-eight proof and replay

The initial argument in [the order-eight paper](paper.pdf) and [its replay](marked-cut.md) covers complete strict preferences via the rotation order. This refinement shares the input bounds for low and high rank, the cost tables and the precomputed middle-rank restrictions. In particular, the [saturation result](four-side-exact.md) requires all 64 partnerships for an excess over 268. For classification one must also rule out equality at smaller budgets. The new calculation includes all cost splits, even below saturation.

Rebuild the numerical input cache with the [original commands](marked-cut.md#reproduction) up through the completed invocation of rank-survivors.py. Keep the binaries used to create the cache. The join checks 20 input hashes and the cache is intentionally local. Run from this directory with C++17 and Python 3.10 or newer, keeping assertions enabled.

~~~sh
set -eu
sh marked-run.sh main classify > classify-main.local.txt
cmp classify.txt classify-main.local.txt
sh marked-run.sh audit classify > classify-oracle.local.txt
cmp classify-audit.txt classify-oracle.local.txt
python3 marked-join.py --classify --audit > classify-check.local.txt
cmp classify-join.txt classify-check.local.txt
python3 marked-join.py --audit > original-check.local.txt
cmp marked-join.txt original-check.local.txt
c++ -O3 -std=c++17 -DCUT_POLYNOMIAL rank-twelve.cpp -o rank-polynomial.local
./rank-polynomial.local 5000000 raw > rank-poly.local.txt
cmp rank-polynomial.txt rank-poly.local.txt
python3 polynomial.py > poly.local.txt
cmp polynomial.txt poly.local.txt
python3 latin-maximizers-verify.py > classified.local.txt
cmp latin-maximizers-verified.txt classified.local.txt
python3 schedules/verify.py > eight.local.json
cmp schedules/best.json eight.local.json
~~~

* [24 changes of cut and 18 shifts toward a six](weighted-proof.md#a-stricter-middle-rank-calculation) leave 1,668 rows. They give [63 comparisons](classify-join.txt) using the minimum necessary count over each group, even when requirements differ by labeling. The initial rank-two sides need no separate search after the shifts. The detection threshold is 268. The older 269 mode remains unchanged.
* The [main run](classify.txt) and [audit](classify-audit.txt) have different traversal totals. The audit drops the cover and commuting-order rejections, and recomputes every threshold-reaching word by enumerating its ideals, available swaps, cut heads and actual rank. They agree on all reported maxima. See the [pruning audit](marked-cut.md#completeness-audit). Both share the generator. The bound on a nonempty extension counts arbitrary subsets of later events and uses the largest number of old ideals live on a pair. Dropping a cost is safe only when no needed continuation cost can meet its own threshold. The join fails on a missing required floor. No calculation based on one balanced split or on a partial traversal is used.
* The [top-rank run](rank-polynomial.txt) disables the orbit test after fixing the initial marks. It scores 307,200 words. The node cap causes failure on an incomplete traversal. Only one of the four coefficient vectors reaches 268, and that vector has 25 cuts. The equality implication uses [the cut proof](maximum-cuts.md) and [the Latin classification](latin-maximizers.md). The direct stability verifier tests all 40,320 bijections for each of the 38 listed high-count Latin profiles.
* [The integer comparison](polynomial.txt) includes the three long-cycle estimates, the two-grid estimate and the quadratic tests in the exceptional ranks. A maximal chain at rank r contains at least 4+2r distinct swaps. Summing the [six-man link inequality](weighted-proof.md#six-man-link-inequality) is essential for passing from total counts to the polynomial bound. The argument does not assume coefficientwise monotonicity at lower ranks.

## Substitution and orbit counts

~~~sh
set -eu
c++ -O3 -std=c++17 six-links.cpp -o six-links.local
./six-links.local > six-links.local.txt
cmp six-links.txt six-links.local.txt
python3 boundary-polynomial.py > boundary-check.local.txt
cmp boundary-polynomial.txt boundary-check.local.txt
python3 dyadic-orbits.py > orbits-check.local.txt
cmp dyadic-orbits.txt orbits-check.local.txt
~~~

The [six-person replay](six-links.cpp) independently checks the frontier for three initial swaps. It visits all prefixes after fixing those swaps, taking one least order modulo adjacent commutations. Each man carries a mask of all previous events in his past. For a new event the union of these masks is its entire strict past. The previous events outside this union are incomparable with it. Counting those events and their incomparable pairs gives the changes in the pair and triple coefficients. In the two-unit projection the missing initial mark identifies the local block. The [result](six-links.txt) on 67,296,777 prefixes supplies a check on the [earlier frontier](six-exact.txt) without its continuation pruning. It is a check for a history starting at a cut. The general six-person inequality is proved separately.

The [boundary certificate](boundary-polynomial.txt) starts with [the two-unit prefix generator](sparse-upper.py). It assigns disjoint active sets to all four triple supports. The upper vectors, with all labels restored, reduce from 8,175 to 234 by coordinatewise domination and then to 19 by permutation. The [integer calculation](boundary-polynomial.py) checks 19 scalar, 285 vertex and 133 Gram bounds plus the lower bound on the normalizing ratio on the entire real interval [1,2]. It also checks the paired and individual degree bounds by fourth powers. For full degree the individual norm estimate is insufficient. Contracting the matched neighbors first retains the complementary dependence. The levels have one common list of sizes on both sides. Their internal histories and wiring can vary.

The [orbit recurrence](dyadic-orbits.py) enumerates conjugacy classes with a positive fixed count. A second computation uses the actual tree automorphisms through order sixteen, finding [914 elements fixing some schedule](dyadic-orbits.txt) out of 32,768. A third count in review normalized the top pairing and used the diagonal action and exchange of halves. This gives the average of F(g)^4 and F(g²)^2 over the child group, with F the number of child schedules fixed by g. It reproduced the counts at sixteen and thirty-two. The numerical claim counts profiles up to relabeling the two shores independently. It is not a count of lattices or of maximal chains.

## Lean scope

The [real-variable proof](lean/Weighted.lean) uses the existing Lean 4.19.0 and mathlib pin. Run from the lean directory with that dependency setup.

~~~sh
lake env lean -DwarningAsError=true Weighted.lean
~~~

The theorem weightedStrict proves the strict comparison for all real x ≥ 1 given the displayed integer link inequality, d ≤ t and the five numerical regions in the file. These are precisely arithmetic hypotheses, with the proof that histories fall in the regions provided by the incidence argument and the external bounds. The other theorems sum the incidences, check the range and extremal factor for doubling, and propagate a pointwise inequality through any number of iterations. The axiom audits used only propext, Classical.choice and Quot.sound.

The [threshold proof](lean/Marked/Threshold.lean) and [orbit arithmetic](lean/Marked/Orbit.lean) use Lean 4.33.1 with Std, overriding the older parent pin. From lean/Marked run

~~~sh
set -eu
python3 threshold.py > thresholds.local
cmp ThresholdData.lean thresholds.local
lean +leanprover/lean4:v4.33.1 -j1 -DwarningAsError=true -o ThresholdData.olean ThresholdData.lean
LEAN_PATH=. lean +leanprover/lean4:v4.33.1 -j1 -DwarningAsError=true Threshold.lean
lean +leanprover/lean4:v4.33.1 -j1 -DwarningAsError=true Orbit.lean
~~~

The kernel checks agreement of the recorded floors and maxima, uniqueness of the keys, all 63 ceilings recomputed from those floors and maxima, the high-rank multiplicity sum and coefficient comparisons, and the normalized degree constants. It checks the orbit recurrence numerically through k=5 and its five rows at k=3. These computations use kernel reduction with no axioms. None of these files uses an admitted proof, native evaluation as a proof rule or a problem-specific axiom. The input generation, structural implications, exhaustive searches, network inequality and proof of the orbit recurrence remain mathematical or executable arguments. The [earlier Lean checks](lean/README.md) cover the original eight-person witness in a list model. This is not an end-to-end Lean proof of the unrestricted statement.

## Review, attribution and status

Nazeeh Abdul-Hadi selected the conjecture and the unrestricted order-eight target, directed use of saturation and the existing rotation-history search, required a generalization beyond the finite result, and set the verification and publication criteria. OpenAI Codex developed the new arguments, implemented the computations and Lean checks, and prepared the manuscript. Independent Codex reviews used pinned source snapshots. They are computational reviews, not external peer review.

One reviewer checked the two moves against the four-person masks, compared direct and transferred polynomials on 3,752 doubled histories and checked the rank arithmetic independently. Another reconstructed the 19 boundary rows using 1,689 labeled prefix combinations and verified the polynomial tests by direct expansions. That review also tested all subsets of 124 substituted histories at three weights. Independent equality checks recovered the six classes at eight and the counts above. The reviews accepted the specified earlier lemmas as inputs.

The December 2026 status check covered the [formal conjecture](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Paper/IrvingLeatherStableMatchings.lean), [public reduction](https://github.com/lefttosolve2/open-math-agents/pull/18320), [remaining public upper step](https://lefttosolve.com/p/IrvingLeather.irving_leather_pow_two.R2.H2), [Open Proof Network](https://openproofnetwork.org/problems/irving-leather-pow-two/), [OEIS A005154](https://oeis.org/A005154), [Xiu on order six](https://hexagonmath.org/2610.00262v2), [Kawarabayashi, Wada and Yoneda](https://arxiv.org/abs/2611.06604), [Ghorbani and Mnich](https://arxiv.org/abs/2611.06494), and searches of current papers and public code. The [A357271 counterexample](https://lefttosolve.com/p/oeis-a357271) concerns a different proposed sequence. Replaying the order-ten rankings gives 1,008 stable matchings. Ten is not a power of two. The [new lower bounds at nine and eleven](https://hexagonmath.org/2612.00383v1) likewise concern different orders. No independent prior resolution of the general upper bound or of the present classification was located. This search cannot certify priority.

The [updated literature check](prior-work.md) credits Johnson for the maximum at eight. Atashbar subsequently gave the unweighted bound at sixteen for arbitrary internal histories with a single full layer of swaps between two groups of eight.
