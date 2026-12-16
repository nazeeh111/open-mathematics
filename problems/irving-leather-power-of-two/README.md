# Irving–Leather maxima at powers of two

> **Status for citation (2026-12-16, 2.614ⁿ upper bound).** This unrefereed preprint proves that the number M(n) of stable matchings in an instance with n men and n women satisfies M(n) < (1307/500)^n = 2.614^n for every n ≥ 1. This improves the upper bounds 2.81^n of Ghorbani and Mnich (arXiv:2611.06494), whose method it builds on, and 2.999^n of Kawarabayashi, Wada and Yoneda (arXiv:2611.06604); the best known lower bound has base about 2.28, from Irving and Leather (1986). The result holds as far as checked: the arithmetic certificates and the tail step were checked exactly, and a line-by-line read of the charging argument found no gap. We have high confidence in the arithmetic and moderately high confidence in the full theorem. It has not been refereed. Lean 4 checks supporting lemmas only (the meeting-time lemma and finite tables). An expert read of Lemma 3.2 and §4 is still desirable.
>
> Pinned commit: [`a74b354`](https://github.com/nazeeh111/open-mathematics/tree/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/irving-leather-power-of-two) · Paper: [paper.pdf](delay/paper.pdf) (blob `9787154`) · [Lean scope](lean/README.md) · [How to cite](#cite)


## A bound for every order

For **all complete strict profiles** with n ≥ 1 on each side, the number of stable matchings is less than 2.614ⁿ. A bound in terms of each participant's number of stable partners gives 195,472 ≤ M(16) ≤ 1,032,648. The proof tracks when a future partner first appears in a participant's causal past. It uses both time directions of the rotation history.

[Meeting-time paper](delay/paper.pdf) · [LaTeX](delay/paper.tex) · [arXiv source](delay/arxiv.tar.gz) · [Exact tests, review and attribution](delay-verify.md)

## Rank sums over all profiles

> **Status (INV-086, cleared with scope).** A preprint by Nazeeh Abdul-Hadi argues that, for every complete strict preference profile on 2^k couples, the sum over stable matchings of q raised to the men's total partner rank is at most that of the Irving–Leather construction whenever 0<q≤1/2 or q≥2, with equality only for hierarchical profiles; it also shows that any other profile's rank polynomial first differs from the canonical one by being smaller, at a degree no larger than 2(n²−1)/3. The ordinary count at q=1 is not decided. Lean checks the reduction lemmas and finite numerical estimates but not the main inductions, and the result is not refereed.

Weight each stable matching by q raised to the sum of the men's zero-based partner ranks. For **all complete strict preferences** on a power of two couples the canonical construction maximizes the sum for 0 < q ≤ 1/2 and for q ≥ 2. Only hierarchical profiles give equality. The first coefficient at which any other profile differs is smaller and occurs by degree 2(n²−1)/3. This is sharp. The ordinary count at q = 1 lies outside the two intervals.

[Rank-sum paper](rank/paper.pdf) · [LaTeX](rank/paper.tex) · [arXiv source](rank/arxiv.tar.gz) · [Checks, review and attribution](rank-verify.md)

## Translation profiles and intervals

> **Status (INV-084, cleared with scope).** A preprint by Nazeeh Abdul-Hadi argues that ordering the translations of any finite abelian group of order 2^k gives at most a_k stable matchings, where a_k is the Irving–Leather count, with equality exactly for elementary abelian groups ordered by a complete flag; it also gives interpolated bounds at other orders. The argument assumes a 'complete reach' condition on intervals of the exchange history, which general strict preferences need not satisfy. Lean checks only scalar inequalities; the result is not refereed, and it does not settle the unrestricted maximum.

Ordering the translations of any finite abelian group of order 2^k gives at most a_k stable matchings when the complete-reach condition holds. The maximizing orders are precisely the binary ones compatible with a complete flag. The proof works when tracing backward through every interval reaches the entire component of each starting man. It also supplies bounds at intermediate sizes and permits idle participants under the component-size condition.

[Interval paper](interval/paper.pdf) · [LaTeX](interval/paper.tex) · [arXiv source](interval/arxiv.tar.gz) · [Proof checks and scope](interval-verify.md)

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
