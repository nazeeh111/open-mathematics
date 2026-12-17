# Replaying the order-eight proof

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Submission package](arxiv.tar.gz) · [Threshold comparisons](marked-join.txt) · [Primary search](marked-side.txt) · [Audit](marked-audit.txt)

With complete strict rankings and eight agents per side, the computer-assisted conclusion is **M(8) = 268**. The upper bound is conditional on the correctness of the cited intermediate results and executable enumerations in the usual sense of a computer-assisted proof. The general Irving–Leather conjecture remains open here. The next proposed equality is M(16) = 195,472.

## Why the finite reduction covers arbitrary rankings

Take a longest elimination chain from the men's to the women's optimum, meaning a saturated chain in the stable matching lattice. The rotation theorem gives the [shared-men relaxation](sparse-upper.md). An ideal of the original rotation poset is also an ideal when only shared-men precedences are retained. The history has no repeated partner, visits every stable pair and costs at most 56. All ranks in this proof are taken in that relaxed order. Reversing a word also inverts its cycles.

The [width-three proof](sparse-width3.md), [one- and two-cut bounds](two-cuts.md), [rank-two export](survivor-caps.md), [rank-three and rank-four tables](rank-three.md) and [rank-nine-or-higher enumeration](cut-chain-search.md) cover everything outside ranks five through eight. In the [cut lattice](cut-lattice.md) every maximal chain has the same length. Choose a middle cut of ranks (2,3), (3,3), (3,4) or (4,4), using the [representative lemma](canonical-middle.md) over all splits. The earlier [four-side calculation](four-side-exact.md) already proves any excess must visit all 64 partnerships. With those refinements, recording each row above 268 before maximizing gives 5,156 rows at total outward cost 48. Intersecting both marked counts with their rank ceilings leaves 594. The independent replay of this calculation gave the same trace.

The shorter proof below uses the [survivor tables](rank-survivors.md) and [per-key restrictions](refined-four.md) before those extra refinements. It includes **all** costs up to 48 so the saturation implication is unnecessary for this replay. It covers a superset of the remaining saturated histories. In particular, unused edges are allowed at the end of an individual half. Requiring each half in isolation to visit every pair would be unsound.

### Marked counts

Read each side outward, prepending the four marks. This order interval is convex, contains exactly the full cuts in that direction, and has cost c+8. For the lower half undo the marks first from their post-cut assignment. A side ideal occupying d units can be extended over the marks in exactly 2^(4−d) ways. The empty ideal has 16 extensions. Consequently the ideal count P is 16 plus the side score S. The upper input for S at outward cost c is the minimum of the old side ceiling and the exact-rank whole-market bound indexed by **rotation cost c+8**, equivalently by stable-pair budget c+16.

The parent has P₁+P₂−16 plus the mixed term of the [four-cut identity](lean/FourCut.md). At cost 12 the 18 exceptional rows have a six and a three opposite a shared three. Apply the change of cut in Lemma 4.2 of the paper. The [local edge masks](canonical-three.md) force both threes to use disjoint swaps. The two saturated four-person blocks on the new marked side give 100 ideals. No internal edges remain for either opposite bin. The other marked side costs at most 40 and has rank two or three, so the count is at most 262.

For the other 1,278 rows the join computes the necessary marked count for the cheaper side, breaking equal costs toward greater rank. Sorting the six coefficients is used only to group the resulting thresholds. The tested threshold is the minimum over all labelings in the group. The 59 lines beginning with `test` give rank, cost, sorted coefficients with leading zeros omitted, certified ceiling and required value. A missing high entry bounds the count by the reporting floor minus one. Every test checks the corresponding floor exists.

### Completeness audit

* The [generator](cut-chain-fast.cpp) starts with identity partners and swaps 01, 23, 45, 67. Simultaneous renaming suffices. For a changed group the old marks execute first, then any cycles using the group's men, then the new marks. Unchanged actors cannot be intermediate. Fresh cycles are enumerated by least member and every order of the remaining distinct members. The graph stores arcs to **current** owners and permutes columns on every move. The old four marks need not be adjacent in the stored word.
* Every advance changes at least two pairs and costs at least four. The extra budget is the side limit less four per advance. Every man reserves one partner for the last mark. In q remaining advances he can change at most min(q, 7 minus the number of partners already seen) times before that mark. An interposed mover and his displaced partner each require two fresh possibilities within the changed group, one for this exchange and one for the new mark. These are necessary tests.
* Relabelings fix the initial pairing and all retained interval keys. Lexicographic minimization compares the changed set, ordered inner cycles and sorted new pairing. A global least representative under these relabelings and commuting disjoint advances survives. Any intermediate full antichain within a changed interval precludes a cover. A longest chain has only covers. The audit disables cover rejection and both disjoint-order filters.
* The [tail bound](marked-side.hpp) counts extensions for each nonempty subset of new events by the largest number of prefix ideals live on a pair. For d extra participations there are at most 2^floor(d/2)−1 such subsets. A future event cannot be included if an earlier event on any of its men was omitted. This also proves the subset recurrence. A cost without a reported floor is never used by the join. Each two-unit ideal count is computed by discarding events outside the two units and all their descendants. At most four local events remain because there are only eight fresh local edges.
* [Actual rank](cut-chain-rank.hpp) is computed on complete candidate words, including the tail. The [second checker](marked-oracle.hpp) generates ideals directly, tests availability of four swaps at their heads and recomputes the pair histogram. It checks every word reaching a reporting floor in audit mode. Both runs share the cycle generator. The independent review also compared a join with all cost splits against one accelerated by the marked caps. The scope is computational and has not undergone external peer review.

## Reproduction

Use C++17 and Python 3.10 or later with assertions enabled, from this directory. The earlier input certificates and their generators are linked above. The rank-survivor cache is local because it records hashes of compiled binaries. Rebuild the cache on the same machine as the join. Increase the time allowance if needed. Require a completed cache generation and successful comparisons.

```sh
set -eu
python3 schedules/verify.py > best.local.json
cmp schedules/best.json best.local.json
c++ -O3 -std=c++17 sparse-budget.cpp -o missing-budget-first.local
c++ -O3 -std=c++17 balanced-four-data.cpp -o balanced-four-data.local
python3 survivor-caps-check.py
python3 rank-three.py --exact-survivors --budgets > low.local.txt
cmp rank-three-exact.txt low.local.txt
python3 rank-survivors.py --seconds 7200 --grid-filter --cache rank-survivors-cache.local.json > build.local.txt
grep 'COMPLETE seconds' build.local.txt
sh marked-run.sh > main.local.txt
cmp marked-side.txt main.local.txt
sh marked-run.sh audit > audit.local.txt
cmp marked-audit.txt audit.local.txt
python3 marked-join.py --audit > join.local.txt
cmp marked-join.txt join.local.txt
python3 marked-energy.py > energy.local.txt
cmp marked-energy.txt energy.local.txt
```

The [saturation controls](saturation.md) and earlier [full-budget join](four-side-exact.md) remain separate cross-checks. The earlier search caps on whole words play no role in the new upper bound.

## Beyond eight

The weighted Cauchy argument in Section 6 applies to any full swap cut whose two outward sides each break into blocks of up to four marked units. Each four-unit block may spend at most **29** outward participations. The two partitions need not agree. The [energy replay](marked-energy.py) uses the [six-person frontier](refined-four.md) and [budget caps](joint-cut.md). The price of each triple is the minimum budget at which its three pair coordinates and full coordinate fit a frontier row. Summing these minimum prices charges the two-unit prefix twice and the rest at most once. The integer expression uses a common denominator of 810,000. The [results](marked-energy.txt) give a strict exclusion for every power from sixteen on. An independent relaxation using only the triple frontiers and total price at most 45 also passes at 29. Each man can make at most two moves while confined to a two-unit causal support, which proves the extra charge is at most 16.

The estimate fails at cost 30. More generally a single weight cannot be expected to give equality even at the canonical middle cut at sixteen. The two outward functions coincide there. Equality in Cauchy would force t^8 = 1/268² from the empty subset and t^6 = 1/400 from a singleton, since one canonical order-eight block has boundary 20 on a seven-set. These equations are inconsistent. Sharpening the component estimates alone cannot turn this one-parameter inequality into a universal sharp bound. The original cut convolution retains the lost correlations. It also still requires separate control of markets without full cuts.

## Status and verification scope

On 11 December 2026 the [public reduction](https://github.com/lefttosolve2/open-math-agents/pull/18320), [Open Proof Network listing](https://openproofnetwork.org/problems/irving-leather-pow-two/), [upstream formal statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Paper/IrvingLeatherStableMatchings.lean), [November survey](https://arxiv.org/html/2611.06604v1) and [finite-degree paper](https://arxiv.org/html/2611.06494v1) were checked alongside repository and proof-thread searches. That search missed [Jamar Johnson’s earlier proof](https://github.com/alchemist2014/unrestricted-stable-matchings-8/blob/ccd0dd7662cf3cedb30f20b439616438bd6debb3/proof.md), first posted on November 30. Johnson has priority for the value at eight. The December 17 revision credits his result. See [the separate replay](prior-work.md). [Lean scope](lean/README.md) and Section 7 of the paper separate the finite kernel checks, executable searches and mathematical arguments. The [follow-up verification note](weighted-verify.md#review-attribution-and-status) records contributions.


## Building the preprint

The arXiv source archive contains only `paper.tex`, including its references and tables. It uses standard `amsart` and TeX Live packages. Extract into an empty directory and run the following command three times to resolve references.

```sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex
```

Both clean builds used TeX Live 2026 with `SOURCE_DATE_EPOCH=1797483600` and `FORCE_SOURCE_DATE=1`. The extracted source and repository source matched. The final logs contained no warnings, missing references or box errors. Both builds produced the same 11-page PDF. The computational archive cited in the paper is the frozen proof revision.
