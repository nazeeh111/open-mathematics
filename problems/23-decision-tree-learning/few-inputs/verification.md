# Verification of the dimension and influence results

[Paper](few.pdf) · [Source](few.tex) · [Verification commit](https://github.com/nazeeh111/open-mathematics/tree/bebf26d61118f2bf7a40dee57713c2797c12a48d/problems/23-decision-tree-learning) · [Clean Linux replay](https://github.com/nazeeh111/open-mathematics/actions/runs/50048039748/job/154287011997)

## Match to the learning problem

[Blanc, Lange, Qiao and Tan](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf) count target leaves and explicitly permit weak properness. On good draws for a yes-instance the new construction has depth at most $D$ and therefore at most $s=2^D$ leaves. Taking $w=D$, $t=1$, $\delta=1$ gives error $1/s$ and a supplied disjoint DNF. The padded version has $n=s$. For example, $h=\lceil\log_2 D\rceil$ already excludes every polynomial in $n,s,1/\varepsilon$ under Hypothesis 1.1. The unpadded version also works. The conclusion for the general problem has priority in [Wang’s earlier proof](../prior/).

The reduction draws the entire wiring before the first query. It accepts all strings including cyclic tournament outcomes. The answers are those of a single fixed Boolean function. The output is explicit and may have as many parts as the enforced running time permits. In Proposition 7.2 a successful global answer yields a small cover on a fresh uniform point with probability at least $1/8$. A successful local answer need only work jointly over the anchor and the learner. Losing up to $1/2+o(1)$ of the anchors still leaves more than $1/12$ probability of obtaining a cover per attempt. With independent tapes on a common good draw the unconditional lower bound is

$$
(7/8)(1-(11/12)^{20})>2/3.
$$

The simulation tests coverage, decodes, and checks the source assignment. This last check gives one-sided soundness even on failed draws, malformed output or an off-promise target. Corollary 7.3 separately conditions on one rare address. Its stronger influence guarantee is for global answers only.

## What Lean checks

[Independent statement](../barrier/lean/PoolAcceptance.lean) · [Sources](../barrier/lean/Direct/) · [Kernel replay](../barrier/lean/Replay.lean) · [Negative controls](../barrier/lean/reject_changes.py)

Lean and mathlib 4.19.0 checked 4,229 safe declarations from 196 modules across the project. The kernel replay excluded 3,563 unsafe or partial compiler entries. The only transitive axioms were propositional extensionality, classical choice and quotient soundness. All 13 named theorems in the added namespace were replayed, and all 50 negative controls in the project were rejected. The five new mutations change the cost of marks, pin allowance, prescription count, uniformity range or influence inequality.

| File | Checked statement |
| --- | --- |
| [PoolMark](../barrier/lean/Direct/PoolMark.lean) | Given the explicit layout inequalities of Lemma 2.1, the closure pays $d$ per marked row out of $5$ per pin. |
| [PoolPeel](../barrier/lean/Direct/PoolPeel.lean) | Every nonempty allowed request has a row with a free coordinate private to that row within the request. |
| [PoolFill](../barrier/lean/Direct/PoolFill.lean) | One choice of marks works for all subsequent requests, inputs and desired values in an additive commutative group. Only unprotected coordinates in the requested supports can change. |
| [PoolLaw](../barrier/lean/Direct/PoolLaw.lean) | Translation gives a bijection between output fibers. In the finite case all assignments to the specified rows have the same count. |
| [PoolInfluence](../barrier/lean/Direct/PoolInfluence.lean) | Proposition 7.1 for ordinary decision trees, including repeated queries and irrelevant coordinates, with probabilities expressed as counts. |

There are no problem-specific axioms or proof placeholders. The layout inequality is a premise of a deterministic finite lemma. The existence probability, complete cover and tree reductions at these scales, limiting estimates, efficient implementation and bit complexity remain paper arguments. The formalization does not prove the asymptotic conditional lower bounds.

## Reproduction

Using Python 3.10 or newer, from this directory run

```sh
python3 -BO code/storage.py
python3 -BO code/window.py
python3 -B package_preprint.py
```

The two checks recompute the results and compare them with the committed JSON. Their assertions remain active when Python optimization is enabled. The packaging script uses pdfLaTeX and builds twice from fresh extractions of the one-file archive. The two PDFs matched byte for byte under TeX Live 2026. All 23 pages were visually inspected. The PDF audit checked the title, author, abstract, 105 internal links, 10 references and 19 embedded fonts.

* [Storage](code/storage.py) checks all 679,120 nonempty sets of at most four rows of the incidence matrix of the complete bipartite graph with 32 vertices on each side. The whole matrix has rank 63 on 64 rows. The check includes 246,016 sets at equality in the expansion condition, 95,636 simultaneous prescriptions on selected rows, an example of cascading marks and all 42,875 triples of two-group partitions on eight items.
* [Windows](code/window.py) tests three balanced 11-bit functions and their gated layers on the whole cube. It checks all 531,441 signed restrictions across the functions and finds the same 1,438 prime certificates by two methods, including 1,076 leaving at least one address bit free. A dynamic program optimizes the disagreement probability over all adaptive orders and conditional probabilities in the permitted interval. It checks the forcing bound for 1,048,576 eligible anchor and pin pairs.

These small models test individual implications. They do not instantiate the large random coding construction. Three bounded reviews in separate fresh AI contexts covered the raw gates and charges, parameter and time bounds, and the large-influence extension. Clarifications from these checks include the conversion of sign polynomials before binary reduction, independence across sampled blocks, existence of at least one witness block and the allowed output polarity. The reviews are internal and the manuscript is unrefereed.

## Contributions

Nazeeh Abdul-Hadi selected the question and model, requested the unrestricted-target transfer, set the standard for checking previous claims, and directed the continued investigation and public release. Codex developed the additional reductions, estimates, code and formal proofs, prepared the manuscript and ran the checks. The prior conditional solution belongs to Molei Wang. The [source comparison](../direct/literature.md) records the scope and limitations of the novelty search.
