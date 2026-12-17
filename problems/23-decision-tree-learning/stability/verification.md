# Verification of the stability results

[Manuscript](stability.pdf) · [Lean consumer](../barrier/lean/StabilityAcceptance.lean) · [Verified revision](https://github.com/nazeeh111/open-mathematics/tree/6b18ae1e69aef1c19a0fdebdfd2401fbeedbaf86/problems/23-decision-tree-learning) · [Clean Linux job](https://github.com/nazeeh111/open-mathematics/actions/runs/50061248280/job/154332315157)

## Relation to the original problem

[Blanc, Lange, Qiao and Tan](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf) permit weak properness. A depth-$D$ realizing tree supplies the leaf promise $s=2^D$. The lower bound uses error $1/s$. A proposed polynomial clock in the question would be $2^{O(D)}$ on this family. Theorem 1.4 excludes it conditionally even when the least influence is exponentially close to its maximum. [Wang’s earlier conditional result](../prior/) already treats the unrestricted question.

In the global reduction the source appears on a subcube of mass $2^{-D+r}$. Restriction increases the error by at most $2^{D-r}$. Remaining free auxiliary bits are frozen uniformly. For sufficiently large $r$, each decoded tree has probability at least $13/20$ of meeting one third of the source error budget. The majority of three independent decoded trees succeeds with probability at least $2873/4000>2/3$. Running them successively gives a tree with at most the product of their leaf counts. The reduction uses only a constant number of calls and polynomial overhead in the learner's explicit output size.

For local output, the copy of the source is selected from each query’s own address. The simulation of the anchor inserts the uniform source anchor into the active interval and samples all other coordinates independently. For adaptive completion the proof modifies the value transitions on free address bits and the last free bit of a parity, leaving all data transitions unchanged. Conditioning an adaptive process on a later event would require a separate justification. The allowed pin count follows from the actual extraction threshold in [the source proof](../few-inputs/few.pdf), as detailed in Lemma 3.1.

## What has been checked formally

Lean 4.19.0 with the pinned mathlib release replayed **4,453 safe declarations from 206 project modules**. The count is cumulative. It excluded 3,715 unsafe or partial compiler entries. The only transitive axioms were propositional extensionality, classical choice and quotient soundness. The [kernel replay](../barrier/lean/Replay.lean) checks 53 named theorems from the new namespace. The [negative controls](../barrier/lean/reject_changes.py) reached 57 rejections, including mutations of the influence assumptions, required depths, output probability, query cost and error multiplier. No placeholder proof or unproved problem-specific axiom is used.

| Source files in [Direct](../barrier/lean/Direct/) | Checked content |
| --- | --- |
| [StableCount](../barrier/lean/Direct/StableCount.lean), [StableLift](../barrier/lean/Direct/StableLift.lean), [StableParity](../barrier/lean/Direct/StableParity.lean) | Edge and Hamming counts, choice of a child, lift to a signed parity, the factor-two stability estimate and uniqueness of the support at distance below one quarter. A signed parity is specified by its flip rule on every bit. |
| [StablePrefix](../barrier/lean/Direct/StablePrefix.lean), [StableTail](../barrier/lean/Direct/StableTail.lean), [StableGuide](../barrier/lean/Direct/StableGuide.lean) | Exact half disagreement with an oversized parity, existence of a tree with an initial segment inside the recovered support, deficit propagation through the cut and detection by influence. |
| [StableSearch](../barrier/lean/Direct/StableSearch.lean), [StableBuild](../barrier/lean/Direct/StableBuild.lean) | Finite recursive search with the allowed split sets. Under the integer hypotheses it returns an ordinary tree computing the input function, with the stated depth and leaf bounds. |
| [StableLocal](../barrier/lean/Direct/StableLocal.lean) | Containment of sensitive coordinates, pin limit on every input and exactness on at least two thirds under the total-influence condition. |
| [StableTransfer](../barrier/lean/Direct/StableTransfer.lean) | A program for adaptive queries to a pointwise projection or public label, with possible complement, uses at most one source call per query. Pinning a set of bits amplifies the Hamming error by at most the corresponding power of two. The reference influence loss is bounded as well. |

The consumer gives explicit cardinality hypotheses with a nonempty guided interval. A separate unrestricted search theorem covers the fallback. The finite searches use classical choices and access to the mathematical function. The efficient nonadaptive Walsh implementation, parameter specialization, memoization and running time, statistical amplification, adaptive completion projection, prefix allocation and complete conditional lower bounds remain paper arguments. The smaller formal proof of the upper cut bound is in [PoolInfluence](../barrier/lean/Direct/PoolInfluence.lean).

## Reproduction

Use Python 3.10 or newer within this checkout. The [learner](code/learner.py) shares the [deterministic query planner](../quadratic/code/nonadaptive.py) from the width paper. The tests read committed certificates after independently recomputing their contents.

```sh
python3 -BO code/exhaust.py
python3 -BO code/graft.py
python3 -BO code/allocate.py
python3 -B package_preprint.py
```

* [Exhaustive check](code/exhaust.py) covers all 65,536 four-bit functions and 98,292 five-bit functions of depth at most three. The 15-bit oracle case rejects 14 cut states before completing both branches with the actual selector. All 32,768 resulting labels were checked. The 10-bit local example succeeds on 896 of 1,024 anchors, with every returned certificate tested against all completions.
* [Transfer check](code/graft.py) tests the two global modifications and the exceptional case for a surplus address. It verifies exact restriction loss for every error subset of an eight-point source. The local dynamic program checks 2,097,152 anchor and pin pairs over two completion models. In 94,208 positive-error cases the tested multiplier is attained.
* [Allocation check](code/allocate.py) evaluates 804 parameter and item-count combinations and verifies 3,044,247 individual assignments in 9,380 prefix words across 11 instances. The certificate retains the failure of splitting the first unit too early at $D=171,N=10772$. Delaying the split as in Lemma 5.2 leaves 1,363,935 strings unused in that example. The general claim is asymptotic.

The arXiv source archive contains just the LaTeX file with its references. The packaging script built two byte-identical PDFs from independent extractions under TeX Live 2026. All 14 pages were visually inspected. The structural check verified the title, author, abstract, 63 internal links, nine linked references and 20 embedded fonts.

## Credit and review

Nazeeh Abdul-Hadi selected the problem, required a reduction preserving uniform inputs and adaptive queries, set the verification standard and directed the continued investigation and release. Codex developed the stability, algorithmic and lower-bound arguments and prepared the proofs, tests, formalization and manuscript. Three bounded readings in fresh AI contexts assessed the upper bounds, lower-bound transfer and sharper rounding result. Changes included explicit multilinear reduction in both bases, conditional histories for sequential policies and computability of the rounded dimension schedules. The finite stress test led to delayed splitting. This was internal review. The manuscript is unrefereed.
