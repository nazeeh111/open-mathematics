# Verification of the maximum-degree result

[Paper](peak.pdf) · [Source](peak.tex) · [Bundle](peak.tar.gz) · [Lean consumer](../barrier/lean/PeakAcceptance.lean) · [Verification revision](https://github.com/nazeeh111/open-mathematics/tree/06d038515d98706f74025e1699c4c9e5b711a149/problems/23-decision-tree-learning) · [Linux job](https://github.com/nazeeh111/open-mathematics/actions/runs/50569534318/job/156037982074)

## Which problem does the lower bound address?

[Blanc, Lange, Qiao and Tan, pages 1–2](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf) allow a learner to return any explicit tree written within the polynomial time bound, even one larger than the target. [Molei Wang](https://github.com/Lixiaoyiao/learning-theory-lean/blob/cb1a551860214020d9894b7d89ecf31aeef668ca/papers/09_cost_of_returning_decision_tree.pdf) gives the prior conditional barrier under a randomized grid-clique hypothesis. See [the independent audit](../prior/) for the earlier result, its assumptions and its replay.

Here the target can be given in full. On the hard targets the lower bound applies to every returned tree following the split rule. Training may use arbitrary adaptive membership queries. For $n=D^2$ and $s=2^D$, the lower bound in Theorem 1.1 is superpolynomial in $n,s$ at fixed error below one half. Thus no successful run of a polynomial-time learner constrained to this rule can write its required output on those instances. Section 12 explains why this argument can fail when the learner chooses splits for an approximation of the target. There is no unconditional exclusion of unrestricted output.

The [earlier paper](../degree-splits/) established the order at integer factors $H\ge2$. The present strict case resolves the gap between $D\log D$ and $D^2$ left in its scope section. The upper bound in Section 2 uses a simulation from that paper and starts with a known realizing tree. The test is recomputed after each answer. [Midrijanis, page 3](https://arxiv.org/pdf/quant-ph/0403168v2#page=3) instead uses a whole batch of variables selected at once.

## Proof audit

* [Levin, Section 3](https://arxiv.org/pdf/2609.20610) supplies the idea of using a colored binary tree, boundary hits and losses off a random path. The proof here needs a Boolean function with a worst-case depth bound. Sections 5–7 give the word lengths, addresses, delayed guard, padding, shared coordinates, and short-symbol comparisons. Section 11 allows hypothetical prefixes to change, and bounds the cost of intersecting records on an adaptive history. The [literature record](../direct/literature.md) notes the other sources of the construction.
* In Section 8 the AND on the extra positions brings the degree exactly to the integer part of the desired grade. A general sublinear rounding loss would be insufficient when $h=g=0$ and consecutive grades are separated by a constant. The extra fields use $o(m)$ bits in the global packet even when a local $k$ remains bounded.
* A proposed verifier originally left open whether a short certificate could include terminal vertices. There is a concrete failure if the full boundary is not checked. At the final stage, a chain through the terminal leaf can leave only off-path siblings to carry the required symbol. Equation (9) requires $w|S|<k$ in the single-level case, and Section 9 checks the full boundary for all packets. Nonready witnesses obey that cap automatically. In the multilevel case a missing exit through overflow forces the inspected checkpoint. Only the regular scan words must be disjoint along a path. Different emergency arrays may overlap.
* In Section 10, the salt for the maximizing player is selected from the packet pin locations before filling in any name-dependent fields. The exact packet, compatible controller prefix, combined guard and marker test, signal certificate, routing strings and data term occupy disjoint pools for a single activation. In particular the guard and markers are padded **together**. Each later guard loses at least the same number of pinned positions as its truncation. The disjoint top supports in a stage prevent cancellation of the selected coefficient even in characteristic two.
* In Section 11 additional disclosures are made in the analysis alone. They never become pins of the output tree. Both forecast arguments operate before filtering by final goodness or prediction success. A previously chosen vertex prescribes the required directions in its later window. Disjoint windows within a copy permit betting on each forecast at most once, even under interleaving across copies. The uniform mass estimate loses $u$ when converted to a log leaf count. The final choice of $\xi$ accounts for that loss.

## Formal verification

The [pinned workflow](https://github.com/nazeeh111/open-mathematics/blob/06d038515d98706f74025e1699c4c9e5b711a149/.github/workflows/verify-23.yml) ran Lean 4.19.0 on Linux. The separate kernel replay checked 5,127 safe declarations from 242 project modules, including 71 named results in the new namespace. Its transitive axiom list was `propext`, `Classical.choice`, `Quot.sound`. It excluded 4,114 unsafe or partial compiler declarations. The checks include no admitted result or added problem-specific axiom. The [standalone consumer](../barrier/lean/PeakAcceptance.lean) states the test in terms of direct inclusion-exclusion on truth tables. All 80 negative controls were rejected, including nine new ones. One of the nine deliberately substitutes the invalid short-tree cap.

| Part | Checked claims and limits |
| --- | --- |
| [Simulation](../barrier/lean/Direct/PeakCompile.lean), [upper bound](../barrier/lean/Direct/PeakUpper.lean), [prediction](../barrier/lean/Direct/PeakPrediction.lean) | An exact tree with the prescribed real-valued slack rule over an arbitrary field, including the $D^2$ strict depth bound. A rational-field tree with at most $r$ final unrestricted tests and uniform advantage at least $2^{-r}$. Theorems give finite conditions on the phase count. The asymptotic log estimates are in the text. |
| [Isolation](../barrier/lean/Direct/PeakIsolation.lean), [cost](../barrier/lean/Direct/PeakPrice.lean) | Coefficient identities on disjoint pools, origin of an eligible term, degree exclusion from numerical bounds, sign distortion under changes of labels, and conversion from long-path mass to leaves. |
| [Contest](../barrier/lean/Direct/PeakContest.lean), [markers](../barrier/lean/Direct/PeakMarkers.lean) | Honest-side preservation under bisection, routing triangle inequality, comparison uniqueness, merging searches, dyadic cost sum, disjoint reservations and counting payments. |
| [Schedule](../barrier/lean/Direct/PeakSchedule.lean), [exit](../barrier/lean/Direct/PeakExit.lean) | Pin correction for total padding, guard truncation under an explicit prefix condition, sparse forecast count, first exit, the corrected finite height check, and the checkpoint inequalities on overflow. |
| [Forecast](../barrier/lean/Direct/PeakForecast.lean), [packing](../barrier/lean/Direct/PeakPacking.lean), [records](../barrier/lean/Direct/PeakRecords.lean) | Fair parity in a cell closed under one bit flip, exact expectations and two tail bounds for adaptive processes with fair forecast branches, interval packing and union bound, losing half the weight, disjointness off the suffix-match event, and charging distinct coordinates. |

The finite lemmas expose their hypotheses. Applying them to the complete target, including the probabilistic existence proofs, truth of the coding and search invariants, construction of the adapted histories, count of descriptions, and all constant choices, remains a written proof. This is partial formal coverage of the lower bound. The code is not a Lean proof of the full asymptotic theorem.

To repeat the Lean checks from [the Lean directory](../barrier/lean/), use the pinned toolchain and dependencies. The last command below runs the full set of negative controls.

```sh
lake build Barrier Direct Profile
lake env lean -DwarningAsError=true PeakAcceptance.lean
lake env lean -DwarningAsError=true --run Replay.lean all
python3 -BO reject_changes.py
```

## Finite checks and document build

The [commands](README.md#reproduce) regenerate all five outputs with exact comparisons. The Linux run reproduced each file.

* [Phases](code/phases.json) covers all 256 Boolean functions on three bits and 64 additional trees with possible repetitions. In 11,200 simulations the test independently reconstructed eligibility on 60,599 output nodes and checked 206,080 predictions. The grid includes relative slack $1/3$ and $2/5$, additive losses zero and one, characteristics zero, two, three and five, and weak tails.
* [Markers](code/markers.json) checks 282,064 shifted assignments on small trees, 16,704 actual checkpoint paths and 283,040 single-level continuations. Both malformed terminal examples are rejected. This tests the geometry with prescribed obstructions.
* [Claims](code/claims.json) compares the compressed and raw violation positions at 4,583 starts, including 820 wraps, and checks 196,608 salt comparisons and all 1,023 nonempty choices of heavy halves in a 16-copy layout.
* [Activation](code/activation.json) uses a separate 16-bit model with overlapping top supports. It checks 6,561 restrictions, 8,748 coefficient identities and 6,912 tests of degree separation across characteristic zero and five prime characteristics. It is a small algebra test.
* [Wagers](code/wagers.json) enumerates all 65,536 inputs to an interleaved disclosure example with repeated tests and stopping. Both expectation sums are exactly 65,536. It includes cases in which a distant record really could be reused.

Two clean extractions of the one-file archive produced identical 28-page PDFs with TeX Live 2026. The structure check found 21 embedded fonts, 97 internal links and ten linked references. Every rendered page was visually inspected, including renewed inspection of the changed pages after the final layout adjustments. The paper was prepared for submission. No submission was made.

## Contributions and review

Nazeeh Abdul-Hadi selected the question, specified uniform error with adaptive membership queries, allowed weakly proper output, and directed the continued investigation, verification and release. Codex developed the mathematical arguments, implementation, formal proofs and text. Independent readings in fresh AI contexts covered the proof drafts and the integrated paper, including adverse claims, the alphabet and degree scales, interleaved forecasts, and the ordinary evaluator. The single-level validity check came from review of the integrated version. These are internal reviews. The manuscript has not undergone external peer review.
