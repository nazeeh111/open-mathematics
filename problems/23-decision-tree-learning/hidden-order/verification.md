# Checking the hidden order learner

[Overview](README.md) · [Paper](order.pdf) · [Program](code/learner.py) · [Lean statements](../barrier/lean/OrderedAcceptance.lean)

## Reproduce the example

In a checkout of the repository, change to this directory and then to `code`. The following uses only the Python 3.10+ standard library. A word is a tuple of zeros and ones. Its first position has index zero. The input bits are the first four backups, the second four backups and finally the four switches.

```python
from fractions import Fraction
from itertools import product
from cases import missing_one
from compile_ordered import evaluate
from learner import learn

tree, record = learn(12, 19, Fraction(1, 16), missing_one)
errors = sum(evaluate(tree, x) != missing_one(x)
             for x in product((0, 1), repeat=12))
assert (record["queries"], record["leaves"], errors) == (110, 300, 128)
print(record["order"])
```

The oracle `missing_one` returns just one label per request. The call to `learn` sees no wiring. The final enumeration checks accuracy separately. The order is the permutation of the intermediate program. Each internal node of the returned tree is `(position, zero_child, one_child)` in the original numbering, with Boolean leaves.

For all four checks start here in the article directory. Use Bash with ordinary Python assertions enabled. The comparisons are silent on success.

```bash
set -e -o pipefail
cd code
for tool in cases ranks
do
    python3 -B "$tool.py" | cmp - "$tool.json"
done
for tool in products_check price_check
do
    python3 -B "$tool.py" | cmp - "$tool.txt"
done
```

* [cases.py](code/cases.py) enumerates all 199 increasing functions in dimensions zero through four, with a combined 2,880 inputs. The test checks all minimal yes inputs, all outputs of the recovered programs and the final trees, and counts real oracle calls. [Saved output](code/cases.json) also gives the two runs in Section 8.
* [ranks.py](code/ranks.py) checks 2,880 cuts, 44,398 submodular inequalities, 14,213 constrained minimum problems and 85,916 comparisons for filtered families. It compares both layout searches with all permutations in these dimensions. A separate five-variable polynomial shows why evaluating a matrix at a convenient numerical point can miss rank. [Saved counts](code/ranks.json)
* [products_check.py](code/products_check.py) covers all 75 labelled associative tables on one to three letters that satisfy $TT=T$. There are 3,134 comparisons of the return rule and 7,354 interval words for the rectangular case. Twenty-five programs exercise both cases of the conversion. For a threshold on 80 bits, expansion through nine levels gives 46 leaves and unresolved mass $10/512$. [Saved counts](code/products_check.txt)
* [price_check.py](code/price_check.py) computes an optimum by allowing queries from different blocks to interleave arbitrarily. It checks the product inequality on 2,500 pairs and 1,000 triples of partial tasks on two-bit blocks. [Saved counts](code/price_check.txt)

The implementation uses an optional width-four test and a small subset search, described on [page 20](order.pdf#page=20). The [main layout algorithm](code/layout.py) expands minors symbolically with exact integer coefficients. [ordered.py](code/ordered.py) uses a backwards feasibility calculation to enumerate the maximal no inputs of an auxiliary program. [finite_products.py](code/finite_products.py) uses the return tests $vuv=v$. [compile_ordered.py](code/compile_ordered.py) expands each occurrence and counts the actual mass at the depth cutoff. These are research implementations. Constants in the fixed-width guarantee are very large.

## Which arguments have formal proofs?

The [Lean 4.19.0 verification run](https://github.com/nazeeh111/open-mathematics/actions/runs/52408699091/job/162115080621) uses the [pinned tree](https://github.com/nazeeh111/open-mathematics/tree/34137e7c900549d61d7a0d909505c0bcb07b2935/problems/23-decision-tree-learning) and this [workflow](https://github.com/nazeeh111/open-mathematics/blob/34137e7c900549d61d7a0d909505c0bcb07b2935/.github/workflows/verify-23.yml). The checks cover 58 named theorems in the new modules. The workflow checks the list of names against the declarations actually replayed by the kernel.

| Paper argument | Formal content |
| --- | --- |
| Extremal words, Section 1 | [Boundary](../barrier/lean/Direct/OrderedBoundary.lean) proves that the two types together fit into the leaves of every exact tree. |
| Prefix tests, Section 3 | [Trie](../barrier/lean/Direct/OrderedTrie.lean) proves the equivalence in Lemma 3.2, preservation of the suffix on completing a rejection, and uniqueness of a rejected candidate below a fixed maximal no. |
| Query count, equation (8) | [Queries](../barrier/lean/Direct/OrderedQueries.lean) proves the bound on a record of the search. A successful prefix is counted once, and every charged negative search has to pass the cache test, supply a maximal extension and spend at most $n$ further probes. |
| Interleaved tests, Lemma 4.1 | [Task](../barrier/lean/Direct/OrderedTask.lean) defines the optimum accepting price and proves it cannot increase on restriction. [Boxes](../barrier/lean/Direct/OrderedBoxes.lean) and [Product](../barrier/lean/Direct/OrderedProduct.lean) prove the product bound for arbitrary separating trees and disjoint blocks. The formal blocks share one coordinate type. Smaller blocks may be padded with ignored bits. |
| Semigroup tests, Sections 6–7 | [Powers](../barrier/lean/Direct/OrderedPowers.lean) constructs an idempotent power in a finite monoid. [Loop](../barrier/lean/Direct/OrderedLoop.lean) proves the signature swap and profile identity. [Middle](../barrier/lean/Direct/OrderedMiddle.lean) derives the middle replacement from the two side decompositions, their stabilizing idempotents and membership in the full profile. |

With the pinned mathlib installed, run these commands from this article directory.

```sh
cd ../barrier/lean
lake build Barrier Direct Profile
lake env lean -DwarningAsError=true OrderedAcceptance.lean
lake env lean -DwarningAsError=true --run Replay.lean all
```

The [independent formulations](../barrier/lean/OrderedAcceptance.lean) print the dependencies of eight consequences. The only allowed logical principles are propositional extensionality, classical choice and quotient soundness. There are no proof placeholders or problem-specific axioms. The [negative checks](../barrier/lean/reject_changes.py) require rejection of nine altered claims for this work and 358 across the project. Examples include a smaller query budget, changing a maximal no to a yes, a strict product inequality, and switching the sign of the return test.

The formal scope stops before the complete learner. In particular, the code producing the query record, the mixed-rank argument, the sparse algebraic corollary, the discovery of repeated pieces with the required profile, the induction on a factorization forest, runtime and the correspondence with Python rely on the written arguments. A caller should distinguish a checked implication about a search record from verification that the executable always constructs that record.

## Prior work and review

The benchmark is [Blanc, Lange, Qiao and Tan, Section 4](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4). The time guarantee here needs an additional common order of bounded width. Compare the query model of [Nakamura](https://doi.org/10.1016/S0304-3975(99)00267-4), the restricted normal form result of [Domingo, Mishra and Pitt](https://doi.org/10.1023/A:1007627028578), and the [previous work on disjoint substitution](../hierarchies/substitution.pdf). A polynomial query count without the time bound was already available in this project.

The layout recursion is a specialization of [Nagamochi, Theorem 1](https://www.amp.i.kyoto-u.ac.jp/tecrep/ps_file/2012/2012-004.pdf#page=4). The finite-height decomposition uses [Simon’s theorem](https://doi.org/10.1016/0304-3975(90)90047-L) in [Kufleitner’s form](https://arxiv.org/pdf/0710.5130#page=2). The algebraic corollary uses [Nisan’s characterization](https://doi.org/10.1145/103418.103462). Compare [Bhargava, Dutta, Ghosh and Tengse](https://arxiv.org/abs/2411.18981) and [Ramya and Shastri](https://doi.org/10.4230/LIPIcs.FSTTCS.2025.49). The corollary allows a large loss in width, sparse input and a field operation model.

A check of papers, public proof discussions and repositories through 28 December 2026 found no verified general monotone solution. See the [related literature review](../gate-rank/literature.md) and [public problem record](https://aixiv.online/problems/proper-learning-of-monotone-decision-trees-with-membership-queries). The searches cannot establish priority.

## Rebuild the manuscript

Run `python3 -B package_preprint.py` with pdfLaTeX, amsart, amssymb, TikZ, hyperref and microtype. The [builder](package_preprint.py) unpacks the single-source archive into two clean directories and compiles three times in each with shell escape disabled. The two TeX Live 2026 builds were byte-identical. All 22 pages were rendered and visually inspected. The PDF contains 73 internal links, 24 embedded font resources and 13 references with external links. Other TeX installations can produce different bytes.

| File | SHA-256 |
| --- | --- |
| [order.tex](order.tex) | `1c82585a1274d7efd915ccc7a77d082069514cdc2be9866d04f24a209a91832e` |
| [order.tar.gz](order.tar.gz) | `482293bce501efc04ec97a34a573a08400144edc16268fa6c3127345945241dc` |
| [order.pdf](order.pdf) | `5ad2a5f4de34f399f944285fbbd34712cd455536339be7ffcc3f4e8e05f59f1c` |

Nazeeh Abdul-Hadi selected the learning problem, directed the focus on constructive monotone algorithms and set the verification and publication goals. Codex developed the mathematical arguments, programs, Lean proofs and manuscript. Independent AI reviews examined the order search, the tree conversion and the complete preprint. They contributed the leading-monomial proof and sharper filtering and caching arguments, reproduced both switch examples and clarified the sensitivity and formal statements. There has been no human peer review or submission by this workflow.
