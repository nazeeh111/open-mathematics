# Irving–Leather maxima at powers of two

> **Status for citation (2026-12-16, 2.614ⁿ upper bound).** This unrefereed preprint proves that the number M(n) of stable matchings in an instance with n men and n women satisfies M(n) < (1307/500)^n = 2.614^n for every n ≥ 1. This improves the upper bounds 2.81^n of Ghorbani and Mnich (arXiv:2611.06494), whose method it builds on, and 2.999^n of Kawarabayashi, Wada and Yoneda (arXiv:2611.06604); the best known lower bound has base about 2.28, from Irving and Leather (1986). The result holds as far as checked: the arithmetic certificates and the tail step were checked exactly, and a line-by-line read of the charging argument found no gap. We have high confidence in the arithmetic and moderately high confidence in the full theorem. It has not been refereed. Lean 4 checks supporting lemmas only (the meeting-time lemma and finite tables). An expert read of Lemma 3.2 and §4 is still desirable.
>
> Pinned commit: [`a74b354`](https://github.com/nazeeh111/open-mathematics/tree/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/irving-leather-power-of-two) · Paper: [paper.pdf](delay/paper.pdf) (blob `9787154`) · [Lean scope](lean/README.md) · [How to cite](#cite)
>
> Scope: this statement covers only [delay/paper.pdf](delay/paper.pdf). The other results in this folder, including the order-eight classification, have not been independently reviewed.


**At order eight, exactly six profile classes attain the maximum of 268** (author claim, not independently reviewed). This holds for all complete strict preferences, up to separate relabeling of the two sides. All six classes have complementary ranks. At order sixteen, exactly 2,373,632 classes have the canonical stable lattice and hence 195,472 stable matchings (author claim, not independently reviewed). The maximum over all lattice types remains open.

[Classification and weighted bounds (PDF)](weighted/paper.pdf) · [LaTeX](weighted/paper.tex) · [arXiv source](weighted/arxiv.tar.gz) · [Replay, independent checks and contributions](weighted-verify.md) · [Lean scope](lean/README.md)

> **Status (INV-085, cleared with scope).** A computer-assisted preprint by Nazeeh Abdul-Hadi argues that the maximum number of stable matchings between eight men and eight women with complete strict preferences is 268, matching the Irving–Leather construction (1986). The lower bound is certified in Lean; the upper bound rests on exhaustive searches whose main and audit runs replay exactly, but which have not been independently re-implemented or refereed. The conjecture at powers of two from sixteen onward remains open.

**Original order-eight proof.** The marked-interval computation showed M(8) = 268 using 59 threshold comparisons. The follow-up lowers the target by one and uses 63 comparisons to rule out equality below rank twelve.

[Order-eight paper](paper.pdf) · [LaTeX](paper.tex) · [arXiv source](arxiv.tar.gz) · [Pruning audit](marked-cut.md) · [Explicit rankings and 268 stable matchings](schedules/best.json)

## Full layers at order sixteen

**The maximum is 195,472** if a complete sequence of rotations can be arranged in layers covering every participant, with each cycle of even length. The equality cases are exactly the hierarchical profiles. In particular, the bound holds for every ordering of the translations of any group of order sixteen, including nonabelian groups. A criterion using normal subgroups characterizes which orders attain the bound.

The [reduction to pairs](even-cycles.md) works at every even order. Compatible Euler tours preserve the time available to groups exchanging partners in isolation. At sixteen a [calculation with at most 250 states per layer](rounds.md) bounds each coefficient of the antichain polynomial expanded at one. This inequality persists under repeated doubling. Odd cycles and histories that cannot be arranged in full layers remain outside the argument.

[Even-cycle paper](rounds/paper.pdf) · [LaTeX](rounds/paper.tex) · [arXiv source](rounds/arxiv.tar.gz) · [Replay, Lean checks and attribution](rounds-verify.md)

## A bound for every order

For **all complete strict profiles** with n ≥ 1 on each side, the number of stable matchings is less than 2.614ⁿ. A bound in terms of each participant's number of stable partners gives 195,472 ≤ M(16) ≤ 1,032,648. The proof tracks when a future partner first appears in a participant's causal past. It uses both time directions of the rotation history.

[Meeting-time paper](delay/paper.pdf) · [LaTeX](delay/paper.tex) · [arXiv source](delay/arxiv.tar.gz) · [Exact tests, review and attribution](delay-verify.md)

## Rank sums over all profiles

> **Status (INV-086, cleared with scope).** A preprint by Nazeeh Abdul-Hadi argues that, for every complete strict preference profile on 2^k couples, the sum over stable matchings of q raised to the men's total partner rank is at most that of the Irving–Leather construction whenever 0<q≤1/2 or q≥2, with equality only for hierarchical profiles; it also shows that any other profile's rank polynomial first differs from the canonical one by being smaller, at a degree no larger than 2(n²−1)/3. The ordinary count at q=1 is not decided. Lean checks the reduction lemmas and finite numerical estimates but not the main inductions, and the result is not refereed.

Weight each stable matching by q raised to the sum of the men's zero-based partner ranks. For **all complete strict preferences** on a power of two couples the canonical construction maximizes the sum for 0 < q ≤ 1/2 and for q ≥ 2. Only hierarchical profiles give equality. The first coefficient at which any other profile differs is smaller and occurs by degree 2(n²−1)/3. This is sharp. The ordinary count at q = 1 lies outside the two intervals.

[Rank-sum paper](rank/paper.pdf) · [LaTeX](rank/paper.tex) · [arXiv source](rank/arxiv.tar.gz) · [Checks, review and attribution](rank-verify.md)

## Translation profiles and intervals

> **Status (INV-084, cleared with scope).** A preprint by Nazeeh Abdul-Hadi argues that ordering the translations of any finite abelian group of order 2^k gives at most a_k stable matchings, where a_k is the Irving–Leather count, with equality exactly for elementary abelian groups ordered by a complete flag; it also gives interpolated bounds at other orders. The argument assumes a 'complete reach' condition on intervals of the exchange history, which general strict preferences need not satisfy. Lean checks only scalar inequalities; the result is not refereed, and it does not settle the unrestricted maximum.

Ordering all translations of **any finite abelian group** of order 2^k gives at most a_k stable matchings. The maximizing orders are precisely the binary ones compatible with a complete flag. The proof works when tracing backward through every interval reaches the entire component of each starting man. It also supplies bounds at intermediate sizes and permits idle participants under the component-size condition.

[Interval paper](interval/paper.pdf) · [LaTeX](interval/paper.tex) · [arXiv source](interval/arxiv.tar.gz) · [Proof checks and scope](interval-verify.md)

## Classification and larger powers

The [antichain polynomial](weighted-proof.md) of any order-eight history is at most 1 + 28x + 114x² + 100x³ + 25x⁴ for every real x ≥ 1. The doubling law propagates the inequality. The [substitution theorem](substitution.md) allows independent templates of orders two, four and eight and arbitrary connections between groups at every scale. Its endpoint and grouping hypotheses are essential to the proof. The [canonical lattice theorem](canonical-lattice.md) characterizes all profiles with that lattice, with no grouping hypothesis, and counts the [equivalence classes](dyadic-orbits.txt).

For every k the maximum **within recursively split Latin schedules** is exactly a_k. At eight people per side this gives 268. The proof permits independent partitions in the four quadrants at every depth and cycles of arbitrary length at the joins. A finite extension permits any eight-person blocks whose transitions are paired exchanges.

**At order eight, the maximum over all Latin profiles is 268.** In this class the two one-based ranks of every pair sum to nine. A meet-in-the-middle enumeration over 194 graph classes covers every ordered Latin square. When the graph formed by the first four rounds is connected, the sharp maximum is 250. Up to separate relabeling of men and women, six classes attain 268. The next count is 254, attained by 32 classes. A separate argument allows arbitrary independent rankings inside four quadrants of size four and again gives a sharp bound of 268. The marked-interval proof now covers arbitrary rankings.

[Complete Latin enumeration](latin-half.md) · [Connected case](latin-connected.md) · [Maximizing profiles](latin-maximizers.md) · [Balanced-cut proof](quadrant-cut.md) · [Unrestricted threshold decision](history-decision.md)

[Four-block extremal argument](splice.md) · [Recursive theorem](recursive.md) · [Eight-person block extension](paired-boundary.md) · [Independent review](review.md)

**Fixing seven men's rankings also gives exactly 268.** Seven men use their canonical XOR rankings. The eighth man and all eight women have arbitrary complete strict lists. Two finite searches gave the same maximum. More generally, the same bound applies if only the stable-partner lists of those seven men embed in the canonical rankings. For any order, the one-sided common-circle class instead has sharp maximum F_(n+1).

[Seven fixed lists](fixed-xor-seven.md) · [Stable-list test](xor-subsequence.md) · [Exact Fibonacci maximum](circular-forest.md) · [Two exceptions to circular order](circular-exceptions.md)

The earlier [budget calculation](four-side-exact.md) required all 64 partnerships for an excess and left the range 268–278. The [residual graph search](saturation.md) supplies a saturation control. The new [marked search](marked-side.hpp) also admits the smaller budgets and proves the sharp ceiling.

A full cut consists of four incomparable swaps. Its **rank** in the table below means the number of strict advances in a longest chain of full cuts, measured after normalization. The follow-up excludes equality in ranks five through eight.

| Full-cut lattice | Stable matching count | Evidence |
|---|---:|---|
| No full cut, or rank 0 | ≤252 | [Width-three and unique-cut checks](unique-cut.md) |
| Rank 1 or 2 | ≤252 | [Two-cut comparisons](two-cuts.md) |
| Rank 3 | ≤261 | [Exact surviving cuts](rank-three.md) |
| Rank 4 | ≤266 | [Exact surviving cuts](rank-three-exact.txt) |
| Rank 5 | ≤267 | [Refined comparisons](classify-join.txt) |
| Rank 6 | ≤267 | [Refined comparisons](classify-join.txt) |
| Rank 7 | ≤267 | [Refined comparisons](classify-join.txt) |
| Rank 8 | ≤267 | [Refined comparisons](classify-join.txt) |
| Rank 9 | Exactly 230 | [Exhaustive search and witness](cut-chain-search.md) |
| Ranks 10, 11 and 12 | Exactly 250, 254 and 268 respectively | [Exhaustive search and witnesses](rank-ten.md) |

The [cut lattice](cut-lattice.md) has at most [25 full cuts](maximum-cuts.md); equality forces complementary ranks. The [underlying sparse-market proof](sparse-upper.md) gives the normalization and initial estimates. [Lean verification scope](lean/README.md).

With [six fixed men's lists](fixed-six.md), the maximum is 268 for all seven choices of the free pair's XOR difference if there are at least 26 rotations.

At size sixteen, stable-pair graph components of at most eleven men give at most 195,024 stable matchings, below the construction’s 195,472. At every power of two from sixteen onward, components of at most nine men give strictly fewer than the conjectured maximum. [Component proof and replay](component-powers.md)

A [braid search](braid-search.md) exhausts six local replacements from each maximizing Latin representative. It includes complete rankings and direct matching lists for two further profiles. All 880 distinct saturated histories recovered by these searches can also be used as quadrants in the [enlarged size-sixteen splice family](braid-splice.md), whose exact maximum remains 195,472. The [rank-nine splice computation](rank-nine-splice.md) allows all normalized order-eight blocks of cut rank at least nine as additional quadrant choices and gives the same sharp maximum.

## Exact question and status

Write M(n) for the maximum over all complete strict profiles on n participants per side. The question is M(2^k)=a_k, where a_0=1, a_1=2, and a_(k+2)=3a_(k+1)^2−2a_k^4. Irving and Leather constructed the lower bound. The maxima M(1)=1, M(2)=2 and M(4)=10 are known. The new finite computation settles k = 3. No unrestricted proof for k ≥ 4 follows. The [weighted extension](marked-cut.md#beyond-eight) excludes a family with small components at a full swap cut for every larger power.

The cited public reduction separates the lower and upper bounds. See the [status review and references](weighted-verify.md#review-attribution-and-status) for the limits of the novelty search.

[Formal statement](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/Paper/IrvingLeatherStableMatchings.lean) · [Exact live registry](https://lefttosolve.com/api/problems/IrvingLeather.irving_leather_pow_two) · [Reduction](https://github.com/lefttosolve2/open-math-agents/pull/18320) · [Irving and Leather](https://doi.org/10.1137/0215048) · [Thurber](https://doi.org/10.1016/S0012-365X(01)00194-7) · [Kawarabayashi et al., §1.2](https://arxiv.org/html/2611.06604v1) · [Ghorbani and Mnich, Theorem 1](https://arxiv.org/html/2611.06494v1)

## Computations and verification

| Domain | Result | Replay |
|---|---:|---|
| Full layers of even cycles at sixteen | Sharp maximum 195,472 with equality classification | [Transfer, coloring and direct stability checks](rounds-verify.md) |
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

A global maximizer with collision-free compressed stable ranks on either shore must be saturated and have complementary ranks. The [synchronization proof and Lean scope](lean/Synchronized.md) give this implication at every order. At order eight the equality classification now forces complementary ranks for every maximizer. The [endpoint degree restriction](endpoint-degrees.md) gives additional conditions on an extremal support graph.

The [common-round reduction](common-rounds.md) transfers the Latin bound to profiles whose stable pairs are covered by disjoint stable matchings. The [finite decision encoding](history-decision.md) also covers cases without disjoint rounds.

The [224-matching control](saturated-control.txt) has all 64 stable pairs and 28 length-two rotations. Its rank sums vary, it has no nontrivial two-group cut, and each of its 17 four-swap antichains leaves an eight-person component on at least one side. The [checker](saturated-control.py) enumerates its stable matchings, extracts a maximal chain, and tests every four-swap antichain using the shared-men order (exact here because all partners are stable). A general upper bound must handle profiles outside the recursive structure, including normalized chains of unsynchronized rotations. The [asynchronous half-history bound](async-envelope.md) still leaves 104 and 256 candidate endpoint pairs in two tested connected graphs. The marked search handles this gap at eight. At sixteen, the even-cycle proof removes the need to prescribe a split in advance for one class of histories. The general question still requires control of histories outside that class. No claim of priority is made for the restricted results.

## Cite

```bibtex
@misc{AbdulHadi2026LeatherStableMatchings,
  author       = {Nazeeh Abdul-Hadi},
  title        = {Meeting times and an upper bound for the number of stable matchings},
  year         = {2026},
  howpublished = {Unrefereed preprint, GitHub repository nazeeh111/open-mathematics, commit a74b35411980e7a84a0ff5a30eed9ea5ec312ae7},
  url          = {https://github.com/nazeeh111/open-mathematics/tree/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/irving-leather-power-of-two},
  note         = {Software Heritage: swh:1:dir:50cc42fbd1f06ba9a91bc63c8db062e21ff08579;origin=https://github.com/nazeeh111/open-mathematics;anchor=swh:1:rev:838c307ba021c853349260bcc22575464cbe36ae;path=/problems/irving-leather-power-of-two/}
}
```
