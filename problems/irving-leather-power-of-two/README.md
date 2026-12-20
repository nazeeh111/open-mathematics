# Irving–Leather maxima at powers of two

> **Paused with partial results on 20 December 2026.** [Jamar Johnson](https://github.com/alchemist2014/unrestricted-stable-matchings-8/blob/ccd0dd7662cf3cedb30f20b439616438bd6debb3/proof.md) proved **M(8) = 268**. Our [separate proof](changes/paper.pdf) also classifies the maximizers. At sixteen the [consolidated paper](extensions/paper.pdf) gives **195,472 ≤ M(16) ≤ 433,339** for complete strict preferences, using estimates of [Tohid Atashbar](https://github.com/tatashbar/cost-of-a-missing-stable-pair/tree/fd49202220486f0ab53c4bd7c5f66478db7ed565). The unrestricted maximum at sixteen and the general power-of-two conjecture remain open.
>
> [Papers and certificates at the cited revision](https://github.com/nazeeh111/open-mathematics/tree/0bdecb613786209ad40662e770ee0850a33dbf87/problems/irving-leather-power-of-two) · [Lean scope](lean/README.md) · [How to cite](#cite)

The papers are unrefereed. The [Lean construction](lean/BinaryProfile.lean) gives the exact number of stable matchings in a strict example at every power of two. [Lean also proves](lean/ProfileUpper.lean) the unrestricted upper bound $M(n)\le(581/200)^n$. The sharper estimates below include mathematical arguments and finite calculations outside Lean.

## Consolidated results and limits

[Paper](extensions/paper.pdf) · [LaTeX](extensions/paper.tex) · [Self-contained submission archive](extensions/arxiv.tar.gz) · [Verification and attribution](extensions-verify.md)

For $n=2^k$, write $I_n=a_k$, where $a_0=1$, $a_1=2$ and $a_{k+2}=3a_{k+1}^2-2a_k^4$. The goal is $M(n)=I_n$ over all complete strict profiles. The investigation is paused. The first unsettled power is sixteen.

| Hypothesis | Result | Independent checks |
|---|---|---|
| All complete strict profiles at sixteen | $195472\le M(16)\le433339$ | [Directed extensions, two enumerations and integer multipliers](extensions-verify.md) |
| A complete rotation sequence in full layers at sixteen | Maximum 195,472 with 2,373,632 equality classes under separate relabeling. With a missing stable pair the bounds are 170,737 to 190,111. | [Full-layer proof](layers/paper.pdf) · [LaTeX](layers/paper.tex) · [Archive](layers/arxiv.tar.gz) · [Replay](layers-verify.md) |
| Binary orders of the groups, arbitrary internal rankings in every aligned block of eight, $n\ge8$ a power of two | Maximum $I_n$. A family omitting a pair has sharp maximum $I_n-D_n$, where $D_8=20$ and $D_{2s}=I_sD_s$. | [Group proof](groups/paper.pdf) · [LaTeX](groups/paper.tex) · [Archive](groups/arxiv.tar.gz) · [Replay](groups-verify.md) |

The full-layer result includes complementary ranks, where the two ranks of each pair sum to seventeen. It permits cycles of arbitrary length. The group result also holds at 32 for orders of the four groups prescribed by any complete strict four-couple profile. At 64 it allows arbitrary eight-group profiles if the first choices are distinct on both sides within each eight-by-eight cell. That last requirement is unnecessary for binary group orders. In these group-order classes the three possible whole-family counts above the missing-pair threshold are $I_n-9D_n/10$, $I_n-7D_n/10$ and $I_n$.

Deleting a single final swap at sixteen gives 190,112 assignments. The last layer is then incomplete, so the upper bound of 190,111 for full layers with a missing pair does not apply. The two shorter papers above are separate versions of parts of the consolidated paper. The consolidated version is the reference for all three results.

**Rebuilding the paper.** The [source-only submission archive](extensions/arxiv.tar.gz) contains just `paper.tex`, with the bibliography included. From this problem directory, the following builds the manuscript in an empty directory.

~~~sh
set -eu
paper=$(mktemp -d)
tar -xzf extensions/arxiv.tar.gz -C "$paper"
cmp extensions/paper.tex "$paper/paper.tex"
(
    cd "$paper"
    export SOURCE_DATE_EPOCH=1797724800 FORCE_SOURCE_DATE=1
    for pass in 1 2 3
    do
        pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -recorder -file-line-error paper.tex
    done
)
~~~

Two clean TeX Live 2026 builds gave the same 46-page [PDF](extensions/paper.pdf), with SHA-256 `50a889d968634b92c168c5cdbbf0cc5fc73bf5216055434a9a47ec7b41511d27`. The last passes reported no warnings, missing characters, undefined references or box errors. All rendered pages were inspected. Byte equality across different TeX environments is not required. This package has not been submitted to arXiv.

**Remaining obstruction.** The order comparisons used for full layers lose information when a participant sits out an intervening layer. No reduction of arbitrary rankings to a prescribed order of groups has been proved. In the unrestricted calculation the largest upper estimate comes from 119 rotations and a maximal chain of 54 changes of full cut, including a change of at least three swaps. The proof bounds several counts separately. It does not produce a history attaining those estimates. Even the bound on incomparable triples for 120 events is 28,415, compared with 17,592 in the binary history.

## Eight couples

**Priority correction.** [Johnson’s proof](https://github.com/alchemist2014/unrestricted-stable-matchings-8/blob/ccd0dd7662cf3cedb30f20b439616438bd6debb3/proof.md) was posted November 30, before this project’s December papers. The [prior-work check](prior-work.md) explains his two cases and includes a [separate integer replay](johnson-check.py) of his certificates. The [Lean proof](lean/EightCertificate.lean) here shows that the XOR profile has exactly 268 stable assignments in the complete strict model.

The [proof by changes of cut](changes/paper.pdf) uses a linear estimate at width three and a potential on the six pairs of units at width four. Its only numerical inputs are a table on four couples and small polynomial comparisons. Our estimate gives 262 with a missing pair. [Atashbar](https://github.com/tatashbar/cost-of-a-missing-stable-pair/tree/fd49202220486f0ab53c4bd7c5f66478db7ed565) reports the sharp value 248 in this case. All six maximizing classes have complementary ranks. The coefficient bounds obtained by expanding at one hold under iterated doubling.

[LaTeX](changes/paper.tex) · [Submission archive](changes/arxiv.tar.gz) · [Proof checks and credit](changes-verify.md) · [Complete rankings and 268 stable assignments](schedules/best.json)

The [older computation](marked-cut.md) and [first weighted proof](weighted-verify.md) are preserved for comparison. The new proof gives a separate basis for the order-eight conclusion. It has received project reviews and no external referee report. Lean 4 checks the interval budget from actual rankings, local histories, piece comparisons and several counting lemmas. The full upper bound is a written proof.

## Maximal orders near the construction count

An increasing injection preserves comparisons between stable matchings, ordered by the men's preferences. The [maximal orders theorem](embeddings/paper.pdf) gives $n^{\Theta_\epsilon(n^2)}$ nonisomorphic orders with $(1-\epsilon)I_n\le J<I_n$ for any fixed $0<\epsilon<1$, along powers of two. Each is maximal under increasing injections at the same market size. This holds separately for complementary ranks and for orders admitting no increasing injection into any profile with full layers. The latter include explicit examples with 224 matchings at eight and 169,760 at sixteen. Thus reducing all orders to full layers by such injections cannot prove the conjecture. The result leaves open a direct comparison of cardinalities.

[LaTeX](embeddings/paper.tex) · [Submission archive](embeddings/arxiv.tar.gz) · [Tests on strict rankings, Lean scope and credit](embeddings-verify.md)

## Crossing layers at powers of two

The [crossing-layer theorem](bridges/paper.pdf) gives the conjectured maximum $I_n$ when the men split into halves before and after a full middle layer, every event of the layer meets both halves, and this division repeats down to size eight. Inside each eight-man block other than an initial or final block, the missing paths from first events to last events must form a partial matching. In particular, up to three missing partnerships per interior block are allowed. At sixteen the condition on the blocks is vacuous.

In this class the maximum with a missing stable pair is $I_n-D_n$, where $D_8=20$ and $D_{2m}=I_mD_m$. At sixteen this is 190,112. The proof extends [Atashbar's results for recursive histories](https://github.com/tatashbar/cost-of-a-missing-stable-pair/tree/fd49202220486f0ab53c4bd7c5f66478db7ed565). The hypotheses on the middle layers are additional restrictions on a complete rotation sequence.

[LaTeX](bridges/paper.tex) · [Submission archive](bridges/arxiv.tar.gz) · [Computation, Lean scope and credit](bridges-verify.md)

## Minimum support at a rank cutoff

Each exchange is reached from some set of initial couples along chains of people changing partners. The [support theorem](prefixes/paper.pdf) bounds the sum of those set sizes over the first changes of each person. Equality at one common cutoff forces the early changes to join complete blocks of equal size. At full saturation the mean number of men's changes reached from one initial couple is at least $2(n^2-1)/3$. Equality is possible exactly at powers of two. The proof classifies all minimizers, including an example that has no common middle layer. This resolves a structural extremal question. The implication from maximizing the number of ideals to minimizing support remains unproved.

[LaTeX](prefixes/paper.tex) · [Submission archive](prefixes/arxiv.tar.gz) · [Lean proofs, finite tests and credit](prefix-verify.md)

## Four stable partners per person

The [four-partner theorem](degree/paper.pdf) applies at every order when every person on both sides has at most four partners across the stable matchings. It gives $10^{n/4}$, sharp for all multiples of four, and a stronger bound for mixed list lengths. The proof handles cyclic exchanges of arbitrary length and does not require simultaneous rounds.

[LaTeX](degree/paper.tex) · [Submission archive](degree/arxiv.tar.gz) · [Numerical tests, formal scope and credit](degree-verify.md)

## Sixteen couples

The [antichain theorem](separators/paper.pdf) gives the sharp maximum 195,472 when the men can be split into halves so that the exchanges meeting both halves are pairwise incomparable in the order generated by shared men. The maximum with a missing stable pair is 190,112. If any man misses all the exchanges between halves, the bound is 190,110. Any excess over 195,472 would require comparable exchanges across every balanced split on either side.

[LaTeX](separators/paper.tex) · [Submission archive](separators/arxiv.tar.gz) · [Corrected transfer, replay, Lean scope and credit](separators-verify.md)

The earlier [paper on nested windows](windows/paper.pdf) gave **195,472 ≤ M(16) ≤ 434,560** without restrictions on the rotations. On one participant’s line, count the events incomparable with a run of seven chosen exchanges. Even after raising each count to at least 16, the sum for nine overlapping runs is at most 191, or 190 for swaps. The proof tracks who returns from an outside partnership when the run is shortened. It improves the bound on triples at 119 events from 29,093 to 28,637. The unrestricted bound depends on the full-cut result below and on Atashbar’s computer-assisted inequalities.

[LaTeX](windows/paper.tex) · [Submission archive](windows/arxiv.tar.gz) · [Search coverage, exact arithmetic, Lean scope and credit](windows-verify.md)

The [full-cut paper](gates/paper.pdf) bounds the number of eight-event antichains by **1,713** in every exchange history. Equality forces exactly 195,472 ideals in the order generated by shared men's lines. A profile with at least 195,472 stable matchings must have at least 66 rotations. The upper bound 440,937 uses the retained-link and window estimates from [Atashbar's version 1.7](https://github.com/tatashbar/cost-of-a-missing-stable-pair/tree/fd49202220486f0ab53c4bd7c5f66478db7ed565). He proves 445,299 in that version and announces 442,016 and the sharp full-cut count from unpublished work. Our proofs do not use the announcements.

[LaTeX](gates/paper.tex) · [Submission archive](gates/arxiv.tar.gz) · [Proof dependencies, independent checks and credit](gates-verify.md)

The [two-swap theorem](contacts/paper.pdf) gives exactly **195,472** when a complete rotation history begins and ends with full swap cuts and admits a chain changing exactly two swaps per advance. This includes every history admitting 56 strict advances. The proof allows participants to move at different times. It reduces the count to weighted antichains on eight positions. Equality forces a doubling of a binary history on eight couples.

[LaTeX](contacts/paper.tex) · [Submission archive](contacts/arxiv.tar.gz) · [Independent replay, Lean scope and credit](contacts-verify.md) · [Five complete example profiles](contacts-instances.cpp)

The unrestricted question remains open. The [even-cycle theorem](rounds/paper.pdf) gives exactly 195,472 if a complete rotation sequence can be arranged in full layers of even cycles. This covers the translation orders of every group of order sixteen. The [replay and formal scope](rounds-verify.md) give the numerical and structural checks.

## A bound for every order

The [width theorem](width/paper.pdf) rules out any history of width at most $n/5$ for a profile on $n=2^k\ge4$ couples that reaches even a quarter of the Irving–Leather count. Width here refers to the order generated by shared men's lines. The [width verification](width-verify.md) separates this calculation from the unrestricted upper bound in Lean. [LaTeX](width/paper.tex) · [Submission archive](width/arxiv.tar.gz)

[Atashbar](https://github.com/tatashbar/cost-of-a-missing-stable-pair/tree/fd49202220486f0ab53c4bd7c5f66478db7ed565) gives $M(n)<2.475842407^n$ for positive $n$, combining the initial-swap argument with sharper local estimates. Our earlier proof of the 2.575ⁿ estimate branches on the first omitted swap among up to three initial swaps. When two swaps have outputs meeting at one event, omitting one can make the other the last change of two participants. Summing these savings gives an estimate in terms of each person's number of stable partners. At sixteen the separate weight table gives 775,491. The stronger finite estimate above uses a different method.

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

For maximal orders near the construction count use

```bibtex
@misc{AbdulHadi2026Maximal,
  author       = {Nazeeh Abdul-Hadi},
  title        = {Stable matching lattices maximal under order-preserving injections},
  year         = {2026},
  howpublished = {Unrefereed preprint, GitHub repository nazeeh111/open-mathematics, commit 52a8342fd79a0db127cb029e62c76672959e15d6},
  url          = {https://github.com/nazeeh111/open-mathematics/blob/52a8342fd79a0db127cb029e62c76672959e15d6/problems/irving-leather-power-of-two/embeddings/paper.pdf}
}
```

For a balanced split with incomparable exchanges use

```bibtex
@misc{AbdulHadi2026Antichain,
  author       = {Nazeeh Abdul-Hadi},
  title        = {An antichain of exchanges between two halves of a marriage market},
  year         = {2026},
  howpublished = {Unrefereed preprint, GitHub repository nazeeh111/open-mathematics, commit 1d4721c96083614a419db931c6691e1d5b387fd7},
  url          = {https://github.com/nazeeh111/open-mathematics/blob/1d4721c96083614a419db931c6691e1d5b387fd7/problems/irving-leather-power-of-two/separators/paper.pdf}
}
```

For the recursively split class with crossing layers use

```bibtex
@misc{AbdulHadi2026Crossing,
  author       = {Nazeeh Abdul-Hadi},
  title        = {Crossing layers in exchange histories and extremal stable matchings},
  year         = {2026},
  howpublished = {Unrefereed preprint, GitHub repository nazeeh111/open-mathematics, commit 012b73e7e4196cd3db86fe2f33bd2d58c1e8993f},
  url          = {https://github.com/nazeeh111/open-mathematics/blob/012b73e7e4196cd3db86fe2f33bd2d58c1e8993f/problems/irving-leather-power-of-two/bridges/paper.pdf}
}
```

For the consolidated results and the unrestricted estimate at sixteen use

~~~bibtex
@misc{AbdulHadi2026Powers,
  author       = {Nazeeh Abdul-Hadi},
  title        = {Stable matchings at powers of two and an upper bound at order sixteen},
  year         = {2026},
  howpublished = {Unrefereed preprint, GitHub repository nazeeh111/open-mathematics, commit 0bdecb613786209ad40662e770ee0850a33dbf87},
  url          = {https://github.com/nazeeh111/open-mathematics/blob/0bdecb613786209ad40662e770ee0850a33dbf87/problems/irving-leather-power-of-two/extensions/paper.pdf}
}
~~~

For the earlier seven-event estimates use

```bibtex
@misc{AbdulHadi2026NestedWindows,
  author       = {Nazeeh Abdul-Hadi},
  title        = {Nested windows in exchange histories and stable matchings on sixteen couples},
  year         = {2026},
  howpublished = {Unrefereed preprint, GitHub repository nazeeh111/open-mathematics, commit 907150490b6f717a89d9aefb445345d2cd1aa0be},
  url          = {https://github.com/nazeeh111/open-mathematics/blob/907150490b6f717a89d9aefb445345d2cd1aa0be/problems/irving-leather-power-of-two/windows/paper.pdf}
}
```

For the sharp bound on full cuts use

```bibtex
@misc{AbdulHadi2026FullCuts,
  author       = {Nazeeh Abdul-Hadi},
  title        = {Full cuts in exchange histories and an upper bound for stable matchings on sixteen couples},
  year         = {2026},
  howpublished = {Unrefereed preprint, GitHub repository nazeeh111/open-mathematics, commit 6415219929be780e32a10290318a66075127b21b},
  url          = {https://github.com/nazeeh111/open-mathematics/blob/6415219929be780e32a10290318a66075127b21b/problems/irving-leather-power-of-two/gates/paper.pdf}
}
```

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
