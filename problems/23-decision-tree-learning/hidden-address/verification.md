# Checking the hidden address learner

[Overview](README.md) · [Paper](address.pdf) · [Lean statement](../barrier/lean/AddressAcceptance.lean) · [Verification run](https://github.com/nazeeh111/open-mathematics/actions/runs/52476513671/job/162340462122)

## Run the example

In a checkout, start inside this article directory. The code uses the Python 3.10+ standard library. Change to `code` and try the following.

```python
from example import example
from repair_learner import learn, evaluate

counts = {}
tree = learn(12, 5, 3, example, counts)
assert tree is not None
assert counts["queries"] == 994
assert tree[0] == 1 << 10
assert all(evaluate(tree, x) == example(x) for x in range(4096))
print(counts)
```

The oracle [example.py](code/example.py) accepts a single integer with one bit per input. From low to high these are $a,b,c,r,s',x_1,\ldots,x_7$. The learner sees the dimensions and the answer to each query. Each test in the result is a triple of a single-bit mask, its zero child and its one child. A leaf is a Boolean. The distinct-query count stops before the independent enumeration of all labels.

To replay the six checks in Bash, start in the article directory with Python assertions enabled.

```bash
set -e -o pipefail
cd code
for tool in verify check_five check_nested check_field check_transfer check_layers
do
    python3 -B "$tool.py" | cmp - "$tool.json"
done
```

| Check and saved answer | What is compared |
| --- | --- |
| [Single address](code/verify.py) · [JSON](code/verify.json) | All 199 increasing functions in dimensions zero through four, 1,857 eligible choices of a function and a control set, 28,150 input checks and 3,708 candidate cases. Both numberings of the twelve-bit example are checked exhaustively. For the 156-bit window example at $t=7$, the program checks the structural witnesses, including 20,532 implications and 156 closures. It does not enumerate its truth table. |
| [Five bits](code/check_five.py) · [JSON](code/check_five.json) | All 7,581 increasing tables. Of 72,852 choices meeting agreement, 57,954 also meet the two endpoint conditions. There are 445,881 checks of candidate groups, with one fixed packing order and all maximizing ties. |
| [Nested search](code/check_nested.py) · [JSON](code/check_nested.json) | Independent cost minimization through four bits gives 317 promised calls in 946 budget trials. The program also checks all 1,024 words of the ten-bit example with 132 leaves and tests the projections of 55 covering lists. |
| [Field probes](code/check_field.py) · [JSON](code/check_field.json) | The end-to-end run on the nineteenth input bit takes the finite-field branch instead of enumerating all words. It asks 346,074 distinct questions and produces a one-test tree with the correct two leaves. |
| [Terminal composition](code/check_transfer.py) · [JSON](code/check_transfer.json) | The deterministic version uses small-table learners with deliberately repeated tests. It removes unreachable leaves. All 2,880 labels through four bits, both kinds of disjoint product and all 4,096 inputs of the switch example agree. The last tree uses 68 leaves after 94 block merges. |
| [Middle layers](code/check_layers.py) · [JSON](code/check_layers.json) | The finite check tests the three kinds of live edge modulo eight, complementation, even allocation and all address words for $m=4,8,16$. It counts specified layers for $q=16,64,144$. The asymptotic error lower bound uses the proof in Section 7. |

[repair_learner.py](code/repair_learner.py) implements the first algorithm. [nested.py](code/nested.py) implements the search with cost allocations and checks proposed trees against both extreme completions of each leaf. [transfer.py](code/transfer.py) implements the deterministic exact case of Theorem 5.1. It checks prime tuples for the small factors and the terminal factor together, using the same bound on successful tuples. The terminal callback is responsible for its own time limit. The randomized validation argument is a paper proof. These are reference programs using recursion and explicit trees. The interpreter's stack and memory limit the sizes one can run directly.

## What Lean proves

The [acceptance file](../barrier/lean/AddressAcceptance.lean) restates the claim using an increasing predicate on subsets of a finite universe. The control set occurs only in an existence hypothesis. Each section has at most $w$ data positions where an edge changes the answer. Comparable nonconstant sections must agree.

| Source | Checked content |
| --- | --- |
| [Rule](../barrier/lean/Direct/AddressRule.lean), [sharing](../barrier/lean/Direct/AddressShared.lean), [packing](../barrier/lean/Direct/AddressPacking.lean) | After a data loss, a minimal repair consists entirely of controls or entirely of data. The maximal disjoint search records a shared repair when one is needed. |
| [Choice](../barrier/lean/Direct/AddressChoice.lean), [proposals](../barrier/lean/Direct/AddressOptions.lean), [endpoints](../barrier/lean/Direct/AddressEndpoints.lean) | At most two proposals suffice. One comes from the address when the endpoint hypotheses hold. |
| [Restrictions](../barrier/lean/Direct/AddressPins.lean), [tables](../barrier/lean/Direct/AddressTable.lean), [trees](../barrier/lean/Direct/AddressTree.lean) | Pins, table completeness, output semantics, depth, freshness and the number of leaf occurrences. |
| [Search](../barrier/lean/Direct/AddressSearch.lean), [recovery](../barrier/lean/Direct/AddressRecovery.lean), [hidden address](../barrier/lean/Direct/AddressPromise.lean) | A successful tree is correct on any increasing input. Under the address promise the defined learner succeeds, agrees on every word, repeats no test on a path, has depth at most $k+w$ and uses at most $2^{k+w}$ leaves. The abstract sum of table charges includes trials that fail. |

With the pinned toolchain and mathlib installed, run these commands from the article directory.

```bash
cd ../barrier/lean
lake build Barrier Direct Profile
lake env lean -DwarningAsError=true AddressAcceptance.lean
lake env lean -DwarningAsError=true --run Replay.lean all
python3 -BO reject_changes.py
```

The [replay](../barrier/lean/Replay.lean) includes 68 named results under `Direct.Address`. The six independently formulated consequences use only propositional extensionality, classical choice and quotient soundness. There are no proof placeholders or unproved problem-specific axioms. The [negative tests](../barrier/lean/reject_changes.py) require rejection of nine altered address statements and 367 alterations across the full project. The [workflow at the tested revision](https://github.com/nazeeh111/open-mathematics/blob/9aea45d5156dd4b2651c161a9253cd1c4e4c6fda/.github/workflows/verify-23.yml) records the checks on the verification branch.

**Limits of the formal result.** Lean uses classical choices of minimal witnesses and tie breakers. Its table charge is a mathematical recurrence. Efficient discovery by membership queries, the full operation count, correspondence with Python, the nested and terminal theorems and the two structural comparisons rely on the written proofs. In particular, the formal result has an extra hypothesis beyond the leaf bound in [COLT 2022, Section 4](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4).

## Rebuild the manuscript

Run `python3 -B package_preprint.py` with pdfLaTeX, amsart, amssymb, TikZ, microtype and hyperref. The [builder](package_preprint.py) verifies the single-file source bundle, unpacks it in two clean directories and runs three passes in each, with shell escape disabled. The TeX Live 2026 builds were byte-identical. All 21 pages including five figures were rendered and visually inspected. The checked PDF has 82 internal links, 19 embedded font resources and 12 linked references. Another TeX installation can produce different bytes.

| File | SHA-256 |
| --- | --- |
| [address.tex](address.tex) | `38f0d4b4008a7ef6a0604d07d38867f947ffbdb8a24efa2795e701e0f0f3998f` |
| [address.tar.gz](address.tar.gz) | `605ca42c42084b3d0f96dd5e5d87430a7f62ae8938e3b581c243f74cc0c8d898` |
| [address.pdf](address.pdf) | `09a8b030fbc09814e1467d56f414d81ca9c563e5e3cf5c5132a641be5c4469ac` |

## Context and review

The [earlier hidden controls result](../hidden-controls/) permits more general tests with a fixed certificate bound. Here the width can grow, at the price of agreement between comparable live sections. The learner applies to the last example in [Switching between matroid tests](../gate-rank/orientations.pdf#page=27). Compare also the [classical address construction](https://doi.org/10.1016/S0019-9958(85)80036-X), [read-restricted dualization](https://doi.org/10.1023/A:1007627028578) and the [finite-field construction](https://doi.org/10.1002/rsa.3240030308). A check of papers, [public discussions and repositories](../gate-rank/literature.md) and the [problem listing](https://aixiv.online/problems/proper-learning-of-monotone-decision-trees-with-membership-queries) through 29 December 2026 found no verified resolution for general increasing targets. This search cannot establish priority.

Nazeeh Abdul-Hadi selected the problem, directed the investigation toward constructive monotone learning and set the goals for verification and exposition. Codex developed the mathematical arguments, programs, Lean proofs, figures and manuscript. Four independent AI reviews examined the two-choice lemma, composition and structural comparisons, complete manuscript and formal scope. They prompted the optimality qualification for cost reduction, the explicit removal of unreachable leaves in the terminal argument and the field-branch test. There has been no human peer review or submission by this workflow.
