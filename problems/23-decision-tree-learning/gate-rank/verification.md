# Verification and contributions

**Status on 24 December 2026.** These are unrefereed constructive partial results and an unconditional lower bound for restricted split rules. They do not settle the unrestricted [monotone-target question](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4). The [literature and reduction audit](literature.md) identifies the prior results and the limits of the earlier reductions.

## Proof obligations

* In [Learning near the extremal-point bound](profiles.pdf), Theorem 1.1 concerns the **actual optimum** $L$ and the extremal count $H$. Both are hidden. The proof of Theorem 2.2 limits the search to pairs of subsets of short witnesses and their immediate successors. It needs completeness only at actual comparator prefixes. A terminal returned anywhere must still satisfy its conditional error bound. One upper terminal may expand to $2^h$ actual leaves. The output bound includes that factor. Theorem 1.2 learns exactly, discarding temporary pins before asking the variables of an obstruction. Theorem 6.1 combines this with disjoint formula discovery.
* In [Proper learning via read-once formulas](monotone.pdf), Theorem 1.1 permits arbitrary increasing gates and uses a bound on the number of classes at each gate. The number of membership queries and the number of expanded leaves are polynomial independently of this bound. The discovery and scheduling time depends exponentially on it. Theorem 3.4 proves a factor-seven rank comparison. Section 4 gives the finite search and global cutoff. Theorem 5.6 combines this with a matching outside the admissible modules. Theorem 8.1 permits arbitrary Boolean targets, uses nonadaptive queries and preserves the original leaf budget when fitting under approximate symmetries.
* [Influences and short certificates](greedy.pdf), Theorem 1.1, concerns any fixed $0<\epsilon<1/2$ and $0<\beta\le1$. For suitable $c,\gamma>0$ and $R=D/(1+\Delta+E)$ large, the monotone target has depth at most $D$ on $\Theta(D^{3/2})$ bits. A permitted test can use either a variable of influence at least $\beta$ times the $\lfloor cD^{3/2}\rfloor$-th highest influence minus $c/D$, or a variable in any prime of either label within additive $\Delta$ of its own label's shortest length. A constant mass of paths must reach $cD R^\gamma$ tests or exceed $E$ exceptions. For $\Delta,E=o(D)$ with a pathwise exception cap this rules out polynomial size in $s=2^D$. Section 7 of the gate paper treats a different rule using the intersection of opposite primes at finer accuracy. Both restrictions concern the returned tree.

## Executable evidence

All 39 generated Python reports were reproduced in groups with [replay.py](code/replay.py). The additional [C++17 census](code/census.cpp) was run as a single range and again in two ranges split at row 100. The [checker](code/replay_census.py) matched both totals. [Reproduction commands and conventions](code/README.md) include how to resume. These finite checks establish the indicated instances. They do not prove the asymptotic statements.

| Test | Observed result |
| --- | --- |
| [Automatic learner](code/evidence/adaptive.jsonl) | All 7,780 increasing truth tables on zero through five variables, all 245,472 table-input pairs. The comparison sizes were independently minimized. [Additional cases](code/evidence/adaptive_extra.jsonl) include 80 seeded targets each on six and seven variables. |
| [Class recovery](code/evidence/classes.jsonl) | All tables through five variables. The class histogram agrees with an independent [direct module optimization](code/verify_optimum.py). The [composition trials](code/evidence/compositions.jsonl) check 64 learn-and-compile runs on 10,304 table-input pairs. |
| [Short certificates](code/evidence/rank_lifts.jsonl) | Of 7,581 five-bit targets, 6,267 attain $L=H$. The remaining cases used their leaf excess as a trial budget. [Targeted tests](code/evidence/rank_steps.jsonl) exercise rank-zero repairs, subset witnesses of each sign, a deliberately short diagnostic term limit and a rare cutoff. |
| [Overlapping majorities](code/evidence/cycle_26.jsonl) | On 26 bits the learner used 94,386 distinct memberships, visited 127,968 states and wrote 150 leaves. Every leaf was checked at both corners, certifying zero error. The [larger examples](code/evidence/cycle.jsonl) check the explicit comparison trees through 262 bits. |
| [Four-bit search](code/evidence/local.jsonl) and [separated obstructions](code/evidence/separated.jsonl) | The former found 674 five-bit functions without an obstruction. The latter verified 6,046 obstructions on five-bit tasks, 757 with nonzero temporary pins, against independent module and restriction tables. [Mixed substitutions](code/evidence/separated_extra.jsonl) include a 15-bit case with four failed outer proposals and 294 final leaves. |
| [260-bit membership tests](code/evidence/tail.jsonl) | For the OR of disjoint conjunctions of lengths 2 and 258, the two supplied orders produced 432 and 646 leaves at depth 216. The exact error numerators over $2^{260}$ are 3 and $2^{44}+3$. No error occurred at a shorter leaf. |
| [804-bit substitution](code/evidence/substitution.jsonl) | With a supplied 800-bit control conjunction in a five-slot gate, the writer produced 3,066 leaves at depth 615. Counting all completions gave error $2^{-615}+7\cdot 2^{-803}$ on five cutoff leaves. This checks expansion of a supplied composition. |
| [Greedy tests](code/evidence/greedy.jsonl) | A one-layer example has optimum 146 leaves and optimum 468 under the influence-or-intersection restriction. The broader union rule still achieves 146 here. The asymptotic union lower bound uses the recursive construction in the paper. |
| [Six-bit census](code/evidence/census.jsonl) | Of 7,828,354 functions, 4,209,882 attain $H$. Among these, 100,530 have a root preserving the immediate count that loses globally. In 30,000 functions every minimum-increment root is suboptimal. The [six-bit examples](code/evidence/splits.jsonl) and [seven-bit counterexample](code/evidence/dominance.jsonl) use a separate Python optimizer. |
| [Previous reductions](code/evidence/reuse.jsonl) | Explicit decreasing edges were reproduced on the original direct and logarithmic-depth oracles. |

The [bias-based tests](code/verify_flat.py) use the whole-cube shortcut when it is cheaper. The finite-field generator is also exercised separately. The [sample tests](code/evidence/samples.jsonl) are finite diagnostics. The concentration argument is a written proof.

## Lean 4 and independent checks

The [formal scope and commands](lean/README.md) detail each component and its hypotheses. The local kernel replay checked 634 safe declarations in 24 modules, including 142 named public results. Independent type consumers and all 17 altered-statement checks passed, as did the negative control on the axiom allowlist. No new axioms or admissions were needed. The rank-search recursion, leaf injection, a weighted simulation and uniform truncation have formal proofs. The full learning algorithm, all runtime bounds and the full greedy lower bound remain written arguments.

Fresh AI reviews were given fixed source snapshots. The reviews recomputed small optima, checked the duality and rank arguments, reproduced the census and exercised ordinary trees independently. Among the repairs were the exact full-input cutoff, a later successful witness after failed lifts, separating temporary pins from real answers and testing an interrupted child at the global cutoff. A preliminary simultaneous split argument was replaced after review exposed a gap in its address accounting. The lower-bound paper uses the revised adaptive coupling. These are internal checks. No external refereeing or arXiv submission is claimed.

## Paper builds

Run `python3 -B package_preprint.py profiles`, `python3 -B package_preprint.py monotone` and `python3 -B package_preprint.py greedy` in this directory with pdfLaTeX available. The [packager](package_preprint.py) verifies the archived member and compiles two clean extractions three times each, without shell escape. It checks the logs and requires byte-identical PDFs. The source bundles contain only the corresponding LaTeX file with an inline bibliography. A fresh directory passed to `--keep` retains both build trees.

The checked edition used TeX Live 2026. All 65 final pages were inspected as rendered images. With the optional pypdf library, run [the PDF audit](audit_papers.py) using `python3 -B audit_papers.py`. It checked embedded fonts, destinations, title and author metadata, the abstract, source and bundle equality, and the match between bibliography links and PDF URLs. Exact PDF bytes can vary with the TeX distribution.

| PDF | Pages | Internal links | References | SHA-256 |
| --- | ---: | ---: | ---: | --- |
| [profiles.pdf](profiles.pdf) | 18 | 65 | 11 | `a521f00b5def3c9df3586f51c7c805ececf3efaa5bc4813bfa1ad54bf83cb4f9` |
| [monotone.pdf](monotone.pdf) | 33 | 96 | 20 | `e820822437f20d6acd59fb8049500f12e3c603535379db42266f0a77627f6428` |
| [greedy.pdf](greedy.pdf) | 14 | 27 | 3 | `7ef0a0f8069f89e1c917e4bbd0fda19db25ff170fcf80a4aa73a91c417bca998` |

## Contributions

Nazeeh Abdul-Hadi chose the research problem, the oracle and output model, and the verification goals. An AI assistant developed the mathematical arguments and adversarial examples, prepared the manuscripts, implemented the algorithms and wrote the Lean proofs. Separate AI reviews checked arguments and examples, contributed the sharp three-class example and suggested the local rank-zero repair. The formal replay adapts the [project’s earlier checker](../barrier/lean/Replay.lean). See the [source audit](literature.md) for mathematical antecedents.
