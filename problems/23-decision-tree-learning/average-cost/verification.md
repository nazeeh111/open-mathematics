# Checking the partition and tree costs

[Overview and example](README.md) · [Paper](partitions.pdf) · [Formal statements](../barrier/lean/SixAcceptance.lean)

## Check the original question

Köhler-Schindler and Steif compare the least expected number of bit queries with the least expected number of prescribed bits in a monochromatic partition. See [their manuscript, page 11](https://research.chalmers.se/publication/551459/file/551459_Fulltext.pdf#page=11) and [arXiv:2408.12995](https://arxiv.org/abs/2408.12995). Question 2.1 asks whether the two quantities coincide for monotone functions. We use exactly their independent common-bias law and an increasing function. At every real bias strictly between zero and one the partition is strictly cheaper.

A [worst-case separation by Kothari, Racicot-Desloges and Santha](https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2015.915) concerns different measures. [Sanyal](https://doi.org/10.4230/LIPIcs.STACS.2024.56) studies randomized query composition with product distributions. The proof here needs the loss in one level to be small enough to preserve part of a $1/16$-bit gap. Searches of papers, public discussions and repositories through 28 December 2026 did not locate an earlier answer to the exact monotone question. This is a report of the search, without a guarantee of priority.

## Run the independent finite calculation

From this directory use Python 3.10 or later with ordinary assertions enabled. Both programs use only the standard library.

```bash
set -e -o pipefail
cd code
for tool in gate constants
do
    python3 -B "$tool.py" | cmp - "$tool.json"
done
```

A successful comparison is silent. The [gate calculation](code/gate.py) constructs the rule from the ten triples, runs the tree on all 64 inputs and checks that each input belongs to exactly one of the 20 monochromatic cells. It encodes position one by the low bit. The [full results](code/gate.json) include the following checks.

* The cells have three, four or five fixed positions. There are 2, 6 and 12 cells of these respective widths. At fair bias the cost is $(2\cdot8\cdot3+6\cdot4\cdot4+12\cdot2\cdot5)/64=33/8$. A separate optimization over disjoint covers verifies this minimum without assuming the displayed partition is optimal.
* Each possible first pair of distinct test positions leaves a missing pair after two zero answers. The argument in [Figure 1](partitions.pdf#page=4) handles all 15 unordered pairs. The second position may depend on the first answer.
* Exact rational arithmetic checks the cell prices and the tree optimum for nine biases from $1/20$ to $19/20$. At $p=1/3$ the difference is $325/81-107/27=4/81$. The proof covers the full open interval.
* With a penalty of ten per wrong prediction, the recursion checks 729 restrictions and 1,458 choices of the next bit. At the root a constant costs 320 summed over the inputs. Each first query with optimal continuation costs 268. Dividing by 64 gives $67/16$ even with the option of making errors at this price.

## What Lean proves

[SixGate](../barrier/lean/Direct/SixGate.lean) defines the concrete function. [SixPrice](../barrier/lean/Direct/SixPrice.lean) and [SixPartition](../barrier/lean/Direct/SixPartition.lean) treat intervals and the partition. [SixTree](../barrier/lean/Direct/SixTree.lean) and [SixResults](../barrier/lean/Direct/SixResults.lean) handle the tree and combine the bounds. The statements quantify over all partitions in the model and all valid trees with fresh tests, for every real $0<p<1$. A repeated query on a path can be suppressed since the answer is already known. This last reduction is on paper.

[SixLoss](../barrier/lean/Direct/SixLoss.lean), [SixCounts](../barrier/lean/Direct/SixCounts.lean) and [SixPenalty](../barrier/lean/Direct/SixPenalty.lean) include the penalty-ten optimum. At a leaf the better of the two constant guesses makes as many errors as the smaller label count. The proof gives a universal lower bound and an attaining tree for the integer cost over the whole cube.

The [integrated run](https://github.com/nazeeh111/open-mathematics/actions/runs/52349610240/job/161913596480) passed all 17 steps on the [verification snapshot](https://github.com/nazeeh111/open-mathematics/tree/5aca9ccc91f31236f01ce0083b9177a7c725e61e/problems/23-decision-tree-learning). Its [workflow](https://github.com/nazeeh111/open-mathematics/blob/5aca9ccc91f31236f01ce0083b9177a7c725e61e/.github/workflows/verify-23.yml) regenerates the data, compiles the proof modules and checks separately stated conclusions. [Kernel replay](../barrier/lean/Replay.lean) includes 59 named results in `Direct.Six`. The only allowed transitive logical dependencies are propositional extensionality, classical choice and quotient soundness. There are no placeholders or problem-specific axioms in these proofs. The [negative tests](../barrier/lean/reject_changes.py) rejected all 349 altered checks in the project, including seven for this result.

For a local check, start in this directory with Lean 4.19.0 and the project's pinned mathlib available.

```sh
cd ../barrier/lean
lake build Barrier Direct Profile
lake env lean -DwarningAsError=true SixAcceptance.lean
```

The last command checks the four conclusions in [SixAcceptance](../barrier/lean/SixAcceptance.lean) and prints their axiom dependencies. The full workflow separately checks the imported declarations and the altered versions.

## Rebuild the paper

Run `python3 -B package_preprint.py` in this directory with pdfLaTeX, amsart, amssymb, TikZ, hyperref and microtype. The [builder](package_preprint.py) takes a single source file with embedded vector figures and references. It unpacks the archive into two separate directories, runs pdfLaTeX three times in each with shell escape disabled, rejects warnings and box overflows and checks for identical PDFs. The inspected TeX Live 2026 build has 14 pages, 48 internal links, 25 embedded font resources and six references. Every page was rendered and inspected visually. Different TeX distributions can produce different PDF bytes.

| File | SHA-256 |
| --- | --- |
| [partitions.tex](partitions.tex) | `255854324b795c802ea8dc09faea193c79ea731d26c67e9c5ff07b8577f549d5` |
| [partitions.tar.gz](partitions.tar.gz) | `3dd953ce4ca4c748011c1f22366a447db79f549f0583297b90bb1b021af7fae5` |
| [partitions.pdf](partitions.pdf) | `d4f97bf45396bcbbcdbcd8bf08829ef9d6baee758f4265946ae968677a71f95a` |

## What makes the larger result different

The argument in [Sections 3–5](partitions.pdf#page=5) is analytic. The [arithmetic check](code/constants.py) verifies the numerical inequalities for the [parameters in the paper](code/constants.json), including $133^{36000}>6\cdot 2^{384}\cdot132^{36000}$. It never constructs the intermediate function on $2^{384}$ bits. Neither the existence argument nor the induction on large functions is formalized in Lean.

Three points matter in checking that proof.

1. The middle function has a **one-sided** bound throughout a family of product laws. The small absolute bias used later holds in expectation at a specified stopping time. A particular history can force one.
2. The lower bound allows the algorithm to leave an unfinished block and return to it. The proof first exposes extra information when analyzing prediction. It charges work using the original query record. The second-moment estimate accounts for the selection of which blocks to finish.
3. The comparison is with the mean cost of an **exact** partition. The separate list of cheap cells in [Section 6](partitions.pdf#page=13) leaves some inputs uncovered. The result does not rule out polynomial time for the [learning problem with a small tree promise](https://proceedings.mlr.press/v178/open-problem-blanc22a.html).

Nazeeh Abdul-Hadi selected the learning question, directed the constructive investigation and set the verification and presentation goals. Codex found the example, developed the exact and asymptotic arguments and prepared the programs, Lean proofs and manuscript. Independent AI reviews examined the stopping and cost arguments and the complete manuscript. They suggested the penalty-ten improvement to one-third error and clarified where the bias bound holds. There has been no human peer review or submission by this workflow.
