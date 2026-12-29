# Reproducing the changing-groups result

[Overview](README.md) · [Manuscript](groups.pdf) · [Verification job](https://github.com/nazeeh111/open-mathematics/actions/runs/52526549702/job/162508984491)

## Run the board example

Run this in the `code` directory with Python 3.10 or later. Only the standard library is needed. Integers represent sets by their high bits. A tested position is a mask with a single high bit. A test stores that mask and the two subtrees in order of low and high answers. Leaves are zero or one.

```python
from fractions import Fraction
from groups import learn, predict
from check_groups import changing
from check_prices import measure

rows = ((0, 1, 2), (3, 4, 5), (6, 7, 8))
columns = tuple(zip(*rows))
oracle, n = changing((rows, columns), 1)
tree = learn(n, 1, 100, 2, Fraction(1, 64), oracle)
assert tree is not None
assert measure(tree, (1 << n) - 1, set()) == (88, 11)
assert sum(predict(tree, x) != oracle(x) for x in range(1 << n)) == 8
```

The last line compares every label separately after learning. The positions and the grouping reach the learner only through oracle answers. In [groups.py](code/groups.py), `discover` finds a common set of controls and one exact product for each control word. `recognize` either constructs a product or gives the pins and free bits of an obstruction. `compile_tree` uses a high-answer budget from the negative certificates and the exact fair-coin tail. The program uses explicit work stacks and writes separate copies of subtrees. The size of the output itself can limit the examples that fit in memory.

## Reproduce all finite checks

Start in this article directory. Use Bash with assertions enabled.

```bash
set -e -o pipefail
cd code
python3 -B check_groups.py | cmp - check_groups.txt
python3 -B check_depth.py | cmp - check_depth.txt
for tool in check_rectangle check_prices
do
    python3 -B "$tool.py" | cmp - "$tool.json"
done
```

- [Recognition](code/check_groups.py) · [Saved output](code/check_groups.txt). An independent classifier constructs connected components from shared negative certificates and tests every positive prime in each component. It checked 935 reported obstructions. Among the 788 fits were all 199 increasing functions through four bits at widths one to three, a sample on five bits and examples chosen to exercise each kind of failure. All 16,000 input comparisons agreed at error below the mass of one word. The search rejected 263 insufficient budgets. Additional tests cover 360 capped transversal lists, two nine-bit examples, a 15-bit conflict that retains only five reference positions in an eight-bit obstruction and both 80-bit stopping rules.
- [Rectangles](code/check_rectangle.py) · [Saved output](code/check_rectangle.json). Both roundings of the rectangle, where distinct, through width six and the three-bit example at width one account for 136 one-bit pins. Every original example failed and every pin passed. Ten decision-list cases compare the actual minimum budgets with Proposition 7.1.
- [Tree sizes](code/check_prices.py) · [Saved output](code/check_prices.json). Exact dynamic programming over the first test computes the least number of yes leaves and the least total number of leaves separately. The census covers 7,780 increasing tables through five bits, including 7,768 nonconstant tables and 806 nontrivial products. It checks 24,037 width choices and 96 stopping thresholds. The final example checks the tree structure, distinct internal nodes, no repeated test on a path, and all 2,048 labels for each of four tolerances.
- [Long paths](code/check_depth.py) · [Saved output](code/check_depth.txt). A previous implementation ran out of recursion depth. The new one writes and checks all 1,100 tests and 1,101 leaves of a long OR without changing Python’s recursion limit. The test includes the 1,000-bit case at error $2^{-1000}$.

## Formal statements

The [Lean 4 acceptance file](../barrier/lean/GroupsAcceptance.lean) restates seven consequences over arbitrary finite types. In the product definition each input belongs to one factor. Each yes input contains a set of at most $r$ of that factor's positions that forces it to say yes. Taking all such sets as terms recovers a monotone DNF.

| Formal result | Files |
| --- | --- |
| Width, disjoint factors and closure under pins | [Rule](../barrier/lean/Direct/GroupsRule.lean) and [Face](../barrier/lean/Direct/GroupsFace.lean) |
| Repairs must reach an affected factor. Separate restorations of the same no link positions. Each factor can contain at most $r$ members of a prime. | [Link](../barrier/lean/Direct/GroupsLink.lean) and [Repair](../barrier/lean/Direct/GroupsRepair.lean) |
| All rectangles in the lower bound, including monotonicity, exclusion, every single pin and the dimensions for all $r\ge2$ | [Board](../barrier/lean/Direct/GroupsBoard.lean), [Reject](../barrier/lean/Direct/GroupsReject.lean), [Cover](../barrier/lean/Direct/GroupsCover.lean), [High](../barrier/lean/Direct/GroupsHigh.lean), [Low](../barrier/lean/Direct/GroupsLow.lean) and [Bound](../barrier/lean/Direct/GroupsBound.lean) |
| A failing face meets every control set. A mathematical search branching over free positions finds a set within budget exactly when one exists. | [Face](../barrier/lean/Direct/GroupsFace.lean), [Branch](../barrier/lean/Direct/GroupsBranch.lean) and [Search](../barrier/lean/Direct/GroupsSearch.lean) |

Using the pinned mathlib and Lean 4.19.0, start in the article directory.

```bash
cd ../barrier/lean
lake build Barrier Direct Profile
lake env lean -DwarningAsError=true GroupsAcceptance.lean
lake env lean -DwarningAsError=true --run Replay.lean all
python3 -BO reject_changes.py
```

The [kernel replay](../barrier/lean/Replay.lean) includes 46 named results for this work. The seven acceptance statements report only propositional extensionality, classical choice and quotient soundness. There are no proof placeholders or problem-specific axioms. The [mutation checks](../barrier/lean/reject_changes.py) require rejection of nine alterations here and 376 across the project. See the [tested workflow](https://github.com/nazeeh111/open-mathematics/blob/5dca2a2504e6b9a55842e9880cf25fb85992ed89/.github/workflows/verify-23.yml).

**Scope.** The formal search uses classical choice to take a smallest failing face from all faces, with “failing” defined by the mathematical product predicate. This proves correctness of the branching argument. Finding a small witness efficiently, the $4r^2$ upper bound, the transversal algorithm, time estimates, tree construction, error guarantee and correspondence with Python rely on the written proofs and separate tests.

## Manuscript and context

Run `python3 -B package_preprint.py` in this directory with pdfLaTeX, amsart, amssymb, TikZ, hyperref and microtype. The [builder](package_preprint.py) unpacks the single-file archive in two clean directories and makes three passes in each with shell escape disabled. The TeX Live 2026 outputs were identical. All 16 pages, including five figures, were rendered and visually inspected. The PDF has 68 internal links, 22 embedded font resources and ten linked references. Other installations may give different bytes.

| File | SHA-256 |
| --- | --- |
| [groups.tex](groups.tex) | `2c99243971dfae9f0c01e867d6ebe877396e5680b14e920fd71351eecc071884` |
| [groups.tar.gz](groups.tar.gz) | `7acd5d993a965cd3f3ebf11234700ec028e8f1fc58c94bd54100a03686f4e7e3` |
| [groups.pdf](groups.pdf) | `3381ac36090e764bf68525ddbe157749ca9dcd259e4f9baf7ac855e40b927e37` |

The benchmark is [Blanc, Lange, Qiao and Tan, Section 4](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4). The proof draws on [incremental enumeration](https://doi.org/10.1142/S0129626400000251), [hidden DNF and CNF gates](../weighted-gates/), [the product law for yes leaves](../hidden-address/address.pdf#page=12) and [prior control searches](../gate-rank/orientations.pdf). Compare [the independent small-table search](../gate-rank/pivots.pdf). The five cited project PDFs were checked against their pinned revisions. A review of current papers, [problem records](https://aixiv.online/problems/proper-learning-of-monotone-decision-trees-with-membership-queries), [public arguments and repository work](../gate-rank/literature.md) found no verified resolution for unrestricted increasing targets. These checks cannot establish priority.

Nazeeh Abdul-Hadi selected the problem, directed the investigation toward constructive monotone learning and set the standards for verification and presentation. Codex developed the repair argument, the quadratic family, the quantitative tree construction, the Lean proofs, the programs, the manuscript and its figures. Independent AI reviewers contributed the sharper stopping rule for a merger, the decision-list limitation and checks of the small examples. The counting lemma is stated for live factors. The manuscript and program review also checked the scope of the formal results. No human peer review or submission has taken place through this workflow.
