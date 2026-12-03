# Irving–Leather maxima at powers of two

**Partial result, 2 December 2026.** For complete strict preferences the unrestricted equality remains open. For every k the maximum **within recursively split Latin schedules** is exactly a_k. At eight people per side this gives 268. The proof permits independent partitions in the four quadrants at every depth and cycles of arbitrary length at the joins. A finite extension permits any eight-person blocks whose transitions are paired exchanges.

**At order eight, the maximum over all Latin profiles is 268.** In this class the two one-based ranks of every pair sum to nine. A meet-in-the-middle enumeration over 194 graph classes covers every ordered Latin square. When the graph formed by the first four rounds is connected, the sharp maximum is 250. Up to separate relabeling of men and women, six classes attain 268. The next count is 254, attained by 32 classes. A separate argument allows arbitrary independent rankings inside four quadrants of size four and again gives a sharp bound of 268. Whether every unrestricted profile has at most 268 stable matchings remains open.

[Complete Latin enumeration](latin-half.md) · [Connected case](latin-connected.md) · [Maximizing profiles](latin-maximizers.md) · [Balanced-cut proof](quadrant-cut.md) · [Unrestricted threshold decision](history-decision.md)

[Four-block extremal argument](splice.md) · [Recursive theorem](recursive.md) · [Eight-person block extension](paired-boundary.md) · [Independent review](review.md)

**Fixing seven men's rankings also gives exactly 268.** Seven men use their canonical XOR rankings. The eighth man and all eight women have arbitrary complete strict lists. Two finite searches gave the same maximum. More generally, the same bound applies if only the stable-partner lists of those seven men embed in the canonical rankings. For any order, the one-sided common-circle class instead has sharp maximum F_(n+1).

[Seven fixed lists](fixed-xor-seven.md) · [Stable-list test](xor-subsequence.md) · [Exact Fibonacci maximum](circular-forest.md) · [Two exceptions to circular order](circular-exceptions.md)

**At order eight the unrestricted maximum is between 268 and 278.** The [rank and stable-pair budget calculation](cut-rank-budgets.txt) gives at most 267 matchings when at most 62 stable pairs occur. Reaching 268 therefore requires at least 63 stable pairs and normalized rotation width four. Combining the [budget bounds](joint-cut.md) with the [rank-specific calculation](four-side-exact.md) gives ceilings of 258, 258, 267, 268 and 278 at budgets 60 through 64. The [aligned split table](aligned-tail-splits.json) and the total-count ceiling leave eleven possible cost pairs for an excess. A size-eight counterexample must realize all 64 partnerships. The [saturation search](saturation.md) tests whether the unused pairs can still be reached.

A full cut consists of four incomparable swaps. Its **rank** in the table below means the number of strict advances in a longest chain of full cuts, measured after normalization. The possible ranks of a size-eight counterexample have narrowed to **five through eight**.

| Full-cut lattice | Stable matching count | Evidence |
|---|---:|---|
| No full cut, or rank 0 | ≤252 | [Width-three and unique-cut checks](unique-cut.md) |
| Rank 1 or 2 | ≤252 | [Two-cut comparisons](two-cuts.md) |
| Rank 3 | ≤261 | [Exact surviving cuts](rank-three.md) |
| Rank 4 | ≤266 | [Exact surviving cuts](rank-three-exact.txt) |
| Rank 5 | ≤271 | [Side enumeration](four-side-exact.md) |
| Rank 6 | ≤274 | [Side enumeration](four-side-exact.md) |
| Rank 7 | ≤277 | [Side enumeration](four-side-exact.md) |
| Rank 8 | ≤278 | [Side enumeration](four-side-exact.md) |
| Rank 9 | Exactly 230 | [Exhaustive search and witness](cut-chain-search.md) |
| Ranks 10, 11 and 12 | Exactly 250, 254 and 268 respectively | [Exhaustive search and witnesses](rank-ten.md) |

The [cut lattice](cut-lattice.md) has at most [25 full cuts](maximum-cuts.md); equality forces complementary ranks. The [underlying sparse-market proof](sparse-upper.md) gives the normalization and initial estimates. [Lean verification scope](lean/README.md).

With [six fixed men's lists](fixed-six.md), the maximum is 268 for all seven choices of the free pair's XOR difference if there are at least 26 rotations.

At size sixteen, stable-pair graph components of at most eleven men give at most 195,024 stable matchings, below the construction’s 195,472. At every power of two from sixteen onward, components of at most nine men give strictly fewer than the conjectured maximum. [Component proof and replay](component-powers.md)

A [braid search](braid-search.md) exhausts six local replacements from each maximizing Latin representative. It includes complete rankings and direct matching lists for two further profiles. All 880 distinct saturated histories recovered by these searches can also be used as quadrants in the [enlarged size-sixteen splice family](braid-splice.md), whose exact maximum remains 195,472. The [rank-nine splice computation](rank-nine-splice.md) allows all normalized order-eight blocks of cut rank at least nine as additional quadrant choices and gives the same sharp maximum.

## Exact question and status

Write M(n) for the maximum over all complete strict profiles on n participants per side. The question is M(2^k)=a_k, where a_0=1, a_1=2, and a_(k+2)=3a_(k+1)^2−2a_k^4. Irving and Leather constructed the lower bound. The maxima M(1)=1, M(2)=2 and M(4)=10 are known. The first unresolved power requires either an upper bound of 268 for every order-eight profile or a single profile with at least 269 distinct stable matchings. Larger powers are separate finite targets. An asymptotic exponential bound and a result at a different size each require an additional argument to settle these equalities.

The exact root was rechecked before this investigation. Its R2 lower-bound step was marked solved and its upper-bound step remained open. A search for the exact declaration among upstream pull requests found no proof. The November preprint by Kawarabayashi and coauthors explicitly described the unrestricted maxima for n≥8 as unknown. No universal resolution was identified in the sources checked.

[Formal statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Paper/IrvingLeatherStableMatchings.lean) · [Exact live registry](https://lefttosolve.com/api/problems/IrvingLeather.irving_leather_pow_two) · [Reduction](https://github.com/lefttosolve2/open-math-agents/pull/18320) · [Irving and Leather](https://doi.org/10.1137/0215048) · [Thurber](https://doi.org/10.1016/S0012-365X(01)00194-7) · [Kawarabayashi et al., §1.2](https://arxiv.org/html/2611.06604v1) · [Ghorbani and Mnich, Theorem 1](https://arxiv.org/html/2611.06494v1)

## Computations and verification

| Domain | Result | Replay |
|---|---:|---|
| All order-four profiles, through normalized rotation histories | Maximum 10; 1,859 histories checked against direct enumeration | [Argument and complete witness](size-four.md) |
| Order-eight profiles with at most nine rotations of length two | At most 265 | [Rotation bound](upper.md) |
| All order-eight complementary-rank Latin profiles | Maximum 268; connected first half has maximum 250 | [Finite proof](latin-half.md) |
| Opposite home/away group priorities with arbitrary quadrant rankings | Maximum 268; at most 249 when the groups are not four on every side | [Sharp cut](quadrant-cut.md) |
| One entire shore arbitrary, other shore fixed to any of the 38 high-count Latin tables | Six exact maxima of 268 and 32 of 254 | [Fixed-side solver](fixed-xor-sides.md) |
| Order-eight profiles with at most 44 stable pairs | At most 261 by the finite-degree bound | [Calculation](cut-ranges.md) |
| Four incomparable swaps with preceding and succeeding components of size at most six | At most 268 | [Boundary computation](cut-six.md) |
| Profiles retaining seven ordered rounds of an XOR seed or a one-trade neighbor | Maximum 268; noncomplementary maximum 248 over 435 chain classes | [Gap search](gap-trade.md) |
| All order-eight Latin schedules with only paired transitions | Maximum 268; 24,576 schedules after normalizing the first transition | [Boundary certificate](paired-boundary.md) |
| Order-eight Latin schedules with one length-eight cycle at the middle transition | At most 200 | [Three-transition bound](schedules/middle-cycle.md) |
| Order-eight ordered XOR schedules within two intercalate trades | Maximum 268; 145,668 distinct normalized tables after two successive trades, including returns | [Enumeration](schedules/README.md) |
| Any one man's and one woman's complete rankings replaced in the canonical size-eight profile | Maximum 248 if either ranking changes | [Exact subset optimization](schedules/dual-edit.md) |
| Asynchronous replacements across any two or three consecutive transitions of the canonical size-eight profile | Maximum 268 in all eleven windows | [Complete window search](schedules/window-search.md) |
| Size-16 join with independent blocks from 149,144 order-eight history records | Maximum 195,472 over all four choices and labelings | [Boundary-vector enumeration](splice-catalog.md) |
| Size-32 join of four canonical size-16 blocks | Maximum 104,310,534,400 | [Permutation reduction and numerical replay](schedules/splice-search.md) |

The [order-eight certificate](schedules/best.json) contains both sides' complete rankings and every one of its 268 distinct stable matchings. The [independent checker](schedules/verify.py) enumerates all 40,320 bijections. The count meets the conjectured value.

[Lean 4 verification](lean/README.md) covers the unrestricted equalities at sizes one and two, ten distinct stable matchings at size four, and algebraic and wiring steps of the recursive theorem. Lean also checks fixed matched-participant sets in unbalanced markets and the final arithmetic of the [balanced-cut theorem](lean/Quadrant.md). An [independent local replay of the external proof](lean/ExternalFour.md) verified the unrestricted equality M(4)=10 in Lean 4.33.1 and printed only standard axioms. The finite size-four upper bound also has a separate Python enumeration. The complete recursive extremal argument is written in mathematics. The full upstream all-k declaration remains unproved.

## Where the upper-bound argument stops

The recursive proof controls the number of ways agents in a subset can advance through the schedule. Even a convex combination of canonical boundaries fails to bound every Latin profile on every subset. In the [eight-person example](boundary-obstruction.txt), men 0, 1 and 2 exchange among themselves in each of the first two transitions. Stopping before both, after the first, or after both gives at least three choices on those three men alone. A canonical boundary gives at most two on any triple, under every labeling. The example has 35 stable matchings by [direct enumeration](boundary-obstruction.py). It disproves this proposed intermediate domination property. It leaves the conjectured maximum intact.

A global maximizer with collision-free compressed stable ranks on either shore must be saturated and have complementary ranks. The [synchronization proof and Lean scope](lean/Synchronized.md) give this implication at every order. At order eight, its contrapositive means a global maximizer exceeding 268 would have rank collisions on both shores. The [endpoint degree restriction](endpoint-degrees.md) gives additional conditions on an extremal support graph.

The [common-round reduction](common-rounds.md) transfers the Latin bound to profiles whose stable pairs are covered by disjoint stable matchings. The [finite decision encoding](history-decision.md) also covers cases without disjoint rounds.

The [224-matching control](saturated-control.txt) has all 64 stable pairs and 28 length-two rotations. Its rank sums vary, it has no nontrivial two-group cut, and each of its 17 four-swap antichains leaves an eight-person component on at least one side. The [checker](saturated-control.py) enumerates its stable matchings, extracts a maximal chain, and tests every four-swap antichain using the shared-men order (exact here because all partners are stable). A general upper bound must handle profiles outside the recursive structure, including normalized chains of unsynchronized rotations. The [asynchronous half-history bound](async-envelope.md) still leaves 104 and 256 candidate endpoint pairs in two tested connected graphs. The order-eight rotation bound still permits profiles with ten or more swaps, and a local search around an attaining profile cannot exclude a distant witness. No claim of priority is made for the restricted results. Codex assisted with the mathematical arguments, code, computations and independent agent review.
