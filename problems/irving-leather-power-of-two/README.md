# Irving–Leather maxima at powers of two

> **17 December 2026.** The [initial-swap paper](branching/paper.pdf) gives **M(n) < 2.575ⁿ** for every n ≥ 1 in the complete strict model. [Jamar Johnson](https://github.com/alchemist2014/unrestricted-stable-matchings-8/blob/ccd0dd7662cf3cedb30f20b439616438bd6debb3/proof.md) proved **M(8) = 268**. Our [proof using changes of cut](changes/paper.pdf) also classifies the maximizers. At sixteen the construction gives 195,472 and [Tohid Atashbar](https://github.com/tatashbar/cost-of-a-missing-stable-pair/tree/09cdbffff201fe9959c7af30f0f8e4e099321213) reports an unrestricted upper bound of 476,139. The full power-of-two conjecture remains open.
>
> [Pinned paper and certificates](https://github.com/nazeeh111/open-mathematics/tree/467d3347adf02405c45b5811d177b56309e04b81/problems/irving-leather-power-of-two) · [Lean scope](lean/README.md) · [How to cite](#cite)

The papers are unrefereed. Independent project checks include exact arithmetic and tests on strict rankings. The written arguments supply the structural steps beyond the kernel checks.

## Eight couples

**Priority correction.** [Johnson’s proof](https://github.com/alchemist2014/unrestricted-stable-matchings-8/blob/ccd0dd7662cf3cedb30f20b439616438bd6debb3/proof.md) was posted November 30, before this project’s December papers. The [prior-work check](prior-work.md) explains his two cases and includes a [separate integer replay](johnson-check.py) of his certificates. The [Lean proof](lean/EightCertificate.lean) here shows that the XOR profile has exactly 268 stable assignments in the complete strict model.

The [proof by changes of cut](changes/paper.pdf) uses a linear estimate at width three and a potential on the six pairs of units at width four. Its only numerical inputs are a table on four couples and small polynomial comparisons. Our estimate gives 262 with a missing pair. [Atashbar](https://github.com/tatashbar/cost-of-a-missing-stable-pair/tree/09cdbffff201fe9959c7af30f0f8e4e099321213) reports the sharp value 248 in this case. All six maximizing classes have complementary ranks. The coefficient bounds obtained by expanding at one hold under iterated doubling.

[LaTeX](changes/paper.tex) · [Submission archive](changes/arxiv.tar.gz) · [Proof checks and credit](changes-verify.md) · [Complete rankings and 268 stable assignments](schedules/best.json)

The [older computation](marked-cut.md) and [first weighted proof](weighted-verify.md) are preserved for comparison. The new proof gives a separate basis for the order-eight conclusion. It has received project reviews and no external referee report. Lean 4 checks the interval budget from actual rankings, local histories, piece comparisons and several counting lemmas. The full upper bound is a written proof.

## Minimum support at a rank cutoff

Each exchange is reached from some set of initial couples along chains of people changing partners. The [support theorem](prefixes/paper.pdf) bounds the sum of those set sizes over the first changes of each person. Equality at one common cutoff forces the early changes to join complete blocks of equal size. At full saturation the mean number of men's changes reached from one initial couple is at least $2(n^2-1)/3$. Equality is possible exactly at powers of two. The proof classifies all minimizers, including an example that has no common middle layer. This resolves a structural extremal question. The implication from maximizing the number of ideals to minimizing support remains unproved.

[LaTeX](prefixes/paper.tex) · [Submission archive](prefixes/arxiv.tar.gz) · [Lean proofs, finite tests and credit](prefix-verify.md)

## Four stable partners per person

The [four-partner theorem](degree/paper.pdf) applies at every order when every person on both sides has at most four partners across the stable matchings. It gives $10^{n/4}$, sharp for all multiples of four, and a stronger bound for mixed list lengths. The proof handles cyclic exchanges of arbitrary length and does not require simultaneous rounds.

[LaTeX](degree/paper.tex) · [Submission archive](degree/arxiv.tar.gz) · [Numerical tests, formal scope and credit](degree-verify.md)

## Sixteen couples

The [two-swap theorem](contacts/paper.pdf) gives exactly **195,472** when a complete rotation history begins and ends with full swap cuts and admits a chain changing exactly two swaps per advance. This includes every history admitting 56 strict advances. The proof allows participants to move at different times. It reduces the count to weighted antichains on eight positions. Equality forces a doubling of a binary history on eight couples.

[LaTeX](contacts/paper.tex) · [Submission archive](contacts/arxiv.tar.gz) · [Independent replay, Lean scope and credit](contacts-verify.md) · [Five complete example profiles](contacts-instances.cpp)

The unrestricted question remains open. The [even-cycle theorem](rounds/paper.pdf) gives exactly 195,472 if a complete rotation sequence can be arranged in full layers of even cycles. This covers the translation orders of every group of order sixteen. The [replay and formal scope](rounds-verify.md) give the numerical and structural checks.

## A bound for every order

The proof of the 2.575ⁿ estimate branches on the first omitted swap among up to three initial swaps. When two swaps have outputs meeting at one event, omitting one can make the other the last change of two participants. Summing these savings gives an estimate in terms of each person's number of stable partners. At sixteen the separate weight table gives 775,491. The stronger finite estimate above uses a different method.

[Branching on initial swaps (PDF)](branching/paper.pdf) · [LaTeX](branching/paper.tex) · [Submission archive](branching/arxiv.tar.gz) · [Exact tests, review and credit](branch-verify.md)

The earlier [meeting-time proof](delay/paper.pdf) gave 2.614ⁿ. It uses the degree method of [Ghorbani and Mnich](https://arxiv.org/abs/2611.06494) and payments in both time directions. [LaTeX](delay/paper.tex) · [Submission archive](delay/arxiv.tar.gz) · [Verification record](delay-verify.md)

## Rank sums over all profiles

> **Status (INV-086, cleared with scope).** A preprint by Nazeeh Abdul-Hadi argues that, for every complete strict preference profile on 2^k couples, the sum over stable matchings of q raised to the men's total partner rank is at most that of the Irving–Leather construction whenever 0<q≤1/2 or q≥2, with equality only for hierarchical profiles; it also shows that any other profile's rank polynomial first differs from the canonical one by being smaller, at a degree no larger than 2(n²−1)/3. The ordinary count at q=1 is not decided. Lean checks the reduction lemmas and finite numerical estimates but not the main inductions, and the result is not refereed.

Weight each stable matching by q raised to the sum of the men's zero-based partner ranks. For **all complete strict preferences** on a power of two couples the canonical construction maximizes the sum for 0 < q ≤ 1/2 and for q ≥ 2. Only hierarchical profiles give equality. The first coefficient at which any other profile differs is smaller and occurs by degree 2(n²−1)/3. This is sharp. The ordinary count at q = 1 lies outside the two intervals.

[Rank-sum paper](rank/paper.pdf) · [LaTeX](rank/paper.tex) · [arXiv source](rank/arxiv.tar.gz) · [Checks, review and attribution](rank-verify.md)

## Translation profiles and intervals

> **Status (INV-084, cleared with scope).** A preprint by Nazeeh Abdul-Hadi argues that ordering the translations of any finite abelian group of order 2^k gives at most a_k stable matchings, where a_k is the Irving–Leather count, with equality exactly for elementary abelian groups ordered by a complete flag; it also gives interpolated bounds at other orders. The argument assumes a 'complete reach' condition on intervals of the exchange history, which general strict preferences need not satisfy. Lean checks only scalar inequalities; the result is not refereed, and it does not settle the unrestricted maximum.

Ordering the translations of any finite abelian group of order 2^k gives at most a_k stable matchings when the complete-reach condition holds. The maximizing orders are precisely the binary ones compatible with a complete flag. The proof works when tracing backward through every interval reaches the entire component of each starting man. It also supplies bounds at intermediate sizes and permits idle participants under the component-size condition.

[Interval paper](interval/paper.pdf) · [LaTeX](interval/paper.tex) · [arXiv source](interval/arxiv.tar.gz) · [Proof checks and scope](interval-verify.md)

## Cite

For the maximum at eight cite Jamar Johnson, [*The maximum number of stable matchings in an eight-by-eight market*](https://doi.org/10.5281/zenodo.24759637), November 30, 2026, revised December 2. The [reference revision](revised-papers.txt) of the ten project papers is dated December 17.

For the initial-swap bound use

```bibtex
@misc{AbdulHadi2026Branching,
  author       = {Nazeeh Abdul-Hadi},
  title        = {Branching on initial swaps and the number of stable matchings},
  year         = {2026},
  howpublished = {Unrefereed preprint, GitHub repository nazeeh111/open-mathematics, commit 467d3347adf02405c45b5811d177b56309e04b81},
  url          = {https://github.com/nazeeh111/open-mathematics/tree/467d3347adf02405c45b5811d177b56309e04b81/problems/irving-leather-power-of-two}
}
```

For the earlier meeting-time argument use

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
