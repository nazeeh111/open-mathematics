# Minimum support in exchange histories

[Preprint](prefixes/paper.pdf) · [LaTeX](prefixes/paper.tex) · [Single-source submission archive](prefixes/arxiv.tar.gz) · [Proofs and checks at a75f0cea](https://github.com/nazeeh111/open-mathematics/tree/a75f0ceaa04afe41efee4aee1351f5143a3848c8/problems/irving-leather-power-of-two)

## Statement and scope

At a personal cutoff $h_z$, count up to the first $b_z=\min(h_z,d_z+1)$ partners on each line, including the initial one. Let $Q$ sum the support sizes at the counted changes of both sexes. If the cutoffs of each pair that meets differ by at most one, then $3Q\ge2\sum_z(b_z^2-1)$. The proof gives the difference explicitly. With a common cutoff, equality means that the early changes form a whole order ideal obtained by repeatedly completing two equal blocks and making all partnerships across them. One cutoff suffices. The conclusion places no requirements on the remaining history beyond legal continuation.

For saturated histories this yields a minimum of $2(n^2-1)/3$ for the mean number of men's changes in the future of a starting couple when $n$ is a power of two. The lower bound is strict at every other positive order. Each label attains the mean in every equality case. The recursive description permits arbitrary legal exchanges between completed halves, including odd cycles and asynchronous changes.

For $n=2h$ with every pair present, equality at cutoff $h$ from both ends gives a split into two complete halves, a crossing, then independent histories in the two groups. Splitting an alternating middle cycle into swaps can only increase the count. The numerical assertion at sixteen in Proposition 4.3 uses the computer-assisted theorem for split histories from [Atashbar, version 1.3](https://github.com/tatashbar/cost-of-a-missing-stable-pair/tree/09cdbffff201fe9959c7af30f0f8e4e099321213). It is a conditional consequence of that work. The support theorem and the classification of equality do not rely on any computation. The count of order ideals for an arbitrary history is still a different extremal question.

## Lean 4

Use the [pinned Lean and mathlib 4.19.0 project](lean/README.md). From this problem directory, run the following commands after fetching mathlib.

~~~sh
set -eu
cd lean
for unit in Meeting PrefixCounts PrefixReach PrefixTotal PrefixFuture
do
  lake env sh -c 'LEAN_PATH=.:$LEAN_PATH lean -j1 -s 65536 -DwarningAsError=true -o "$1.olean" "$1.lean"' sh "$unit"
done
~~~

* [Meeting](lean/Meeting.lean) supplies the earlier lemma for a sequence of permutations. All movers of one transition are treated as one event. To apply this to a word of cycles, give each cycle a separate transition.
* [PrefixCounts](lean/PrefixCounts.lean) counts earlier meetings by first arrival times. It proves the truncated list length, the sum of ranks and the available contributions of as-yet-unmet labels.
* [PrefixReach](lean/PrefixReach.lean) constructs the first arrival times from the permutations, proves injectivity on met partners and gives the pair inequality. [PrefixTotal](lean/PrefixTotal.lean) sums it on both sides. The theorem `prefix_total` includes the initial partners of support size one on both sides. Subtracting their contribution gives the stated inequality.
* [PrefixFuture](lean/PrefixFuture.lean) proves the total reach bound and the existence of a label with at least the claimed reach for every nonempty saturated sequence. A label's reach counts noninitial pairs whose support at first formation contains the label. For histories without returns this is the number of men's changes in its inclusive future.

The formal results allow partner returns and count only first encounters. They assume the starting permutation is the identity, as obtained by labeling each woman with the index of her initial partner. A fresh directory containing just the five sources was checked against the pinned library, with warnings as errors. All nine printed dependency lists contained only `propext`, `Classical.choice` and `Quot.sound`. There are no admissions, problem-specific axioms or native proof evaluations. The exact decomposition of the difference, rigidity argument, split corollary and application to strict profiles via the rotation theorem are written proofs. These files provide no unrestricted Lean upper bound at eight or sixteen.

## Finite checks

~~~sh
set -eu
c++ -O3 -std=c++17 -Wall -Wextra -Werror -pedantic prefix-test.cpp -o prefix-test.local
./prefix-test.local > prefix-test.local.txt
cmp prefix-test.txt prefix-test.local.txt
~~~

[The test](prefix-test.cpp) uses the cycle and stabilizer generator of [the branching check](branch-verify.md#comparing-with-strict-rankings). It independently recognizes binary ideals from the lists of visited partners. For each cutoff it checks that each event belongs to one rank band or lies entirely after the cutoff. The truncated list lengths must be powers of two, and for each power of two the corresponding partner sets must be complete blocks on both sides. Thus the test checks the proposed recursive form without using support sizes or the meeting bound. It also tests the identity for varying cutoffs, using all choices from two adjacent integers through three couples and eight deterministic samples per base cutoff above that. The [result file](prefix-test.txt) was regenerated with undefined-behavior sanitization.

| Couples | Representatives | Ordered histories | Histories attaining equality at successive cutoffs |
|---:|---:|---:|:---|
| 1 | 1 | 1 | 1 |
| 2 | 2 | 2 | 2, 2 |
| 3 | 5 | 14 | 14, 4, 4 |
| 4 | 90 | 1,859 | 1,859, 337, 13, 85 |
| 5 | 58,464 | 7,011,835 | 7,011,835, 1,661, 41, 401, 401 |

The four-swap example has zero pair slack and four unused labels counted with multiplicity. Its difference is eight. The asynchronous saturated example on eight has difference zero forward and 48 backward at cutoff eight. Tests on the XOR histories through order 64 recover exactly the dyadic cutoffs.

## Review, references and credit

A bounded independent Codex review in a fresh context examined the proof of the identity and the complete equality classification. The review checked the meeting partition, contact counts, entire three-block exclusion and the converse, and independently reproduced the five-couple equality counts. Its suggested clarification on the transmission of a whole block is in Section 3.3. The original review packet was `ad660e55e983c4d108502d8e5a7d801b214bec411efdf9a5a965f8fd54d56e67`. The revised local packet `a8bdbc2ffe1749327e4e91a0313fd4ffed2d5edc517431d35e9f9d209d57dec6` records the response and the final source with the example checks. This is a project review. External peer review remains outstanding.

The December 17 prior-work search covered the [public upper-bound task](https://lefttosolve.com/p/IrvingLeather.irving_leather_pow_two.R2.H2), the references in the [order-eight audit](prior-work.md), [Ghorbani and Mnich](https://arxiv.org/abs/2611.06494), [Kawarabayashi, Wada and Yoneda](https://arxiv.org/abs/2611.06604), Atashbar's manuscript and searches for exchange histories, cone supports, meeting times and the precise numerical question. I found no prior characterization of equality for a single support cutoff. This search does not establish priority. The distinction from the [rank polynomial result](rank/paper.pdf) is important. Agreement of rank coefficients imposes much stronger conditions on joins. The local meeting inequality is from the previous [meeting-time paper](delay/paper.pdf).

Nazeeh Abdul-Hadi selected the problem, directed the unrestricted investigation and requested the continuation to all powers, independent checks, formalization and publication materials. OpenAI Codex developed the personal cutoff identity and equality argument, wrote the preprint, programs and Lean proofs, and performed the replays and page review.

## Submission build

The archive contains just `paper.tex` including the bibliography. With TeX Live 2026, `SOURCE_DATE_EPOCH=1797483600` and `FORCE_SOURCE_DATE=1`, three pdfLaTeX passes with shell escape disabled in each of two clean extractions produced identical PDFs. Both final logs were free of warnings and box defects. All eleven pages were inspected. The two pages changed after the first visual pass were inspected again, and the other nine rendered identically by byte comparison. No arXiv submission was made.

~~~text
8fdbcd51200d97014e5747f517d4e3a32f9c85ab3f83e2c7a3a63dd688b1c043  paper.tex
26360b4f975137f2f47a5201ab3fefc42be3c70cb4415a66dd2d060ded311338  paper.pdf
8d9dbd735ce4b33a4ed2e8976f83b8e71a128c47fd9acc767e20ede8c2e6620a  arxiv.tar.gz
~~~
