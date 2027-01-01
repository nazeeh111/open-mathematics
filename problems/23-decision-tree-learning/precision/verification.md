# Proof scope and reproducibility

[Paper](precision.pdf) · [Two implementations](code/) · [Formal statement](../barrier/lean/FitAcceptance.lean) · [Linux replay](https://github.com/nazeeh111/open-mathematics/actions/runs/53175927515/job/164668411389) · [Checked revision](https://github.com/nazeeh111/open-mathematics/tree/f9eaaa1410993f6dc4b13fb7f0166ecf7af51a82/problems/23-decision-tree-learning)

## What the result says

In [Blanc, Lange, Qiao and Tan’s formulation](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4), the target has a decision tree of at most $s$ leaves. Membership queries can depend on earlier answers. The output must be an ordinary decision tree. Its error under uniform inputs must be at most $\varepsilon$ with probability at least $2/3$, in polynomial total time including writing the result.

[Theorem 1.1](precision.pdf#page=3) has the required tree output and accuracy. Its time bound improves at high accuracy, but still has a superpolynomial factor in the general fixed-accuracy case. For $t=u$ the procedure keeps the input leaf budget. Other choices of $t$ allow larger trees.

The [Section 5 example](precision.pdf#page=16) forces a cost for this particular search with one fixed precision. [Theorem 6.1](precision.pdf#page=20) learns the same increasing examples in polynomial time. Its additional path description condition is a sufficient condition. The full monotone milestone remains open in this work. [Molei Wang’s conditional obstruction](../prior/) is for the general Boolean class.

## Read the Lean statement first

[CheckFit.accepted](../barrier/lean/FitAcceptance.lean) restates the conclusion of [Direct.Fit.finite_fit](../barrier/lean/Direct/FitFinite.lean) without the abbreviation for its guarantee. The quantifiers matter.

* The input coordinates have a finite linear order. Given integers $s,L,u,t$ with $1\le s$, $2s\le 2^L$, $1\le t\le u$ and a rational $\varepsilon$ with $2\le\varepsilon 2^u$, the theorem supplies a finite multiset of sample words. Its size has an explicit upper bound in the dimension and the required parity bias.
* **The same sample precedes the choice of target.** For every Boolean function admitting a tree of at most $s$ leaves, the program uses the sample and membership access. The existence proof of the small target tree is absent from the program inputs.
* With $r=\lceil u/t\rceil$, the output never repeats a bit on a path, has at most $s^r$ leaves and depth at most $r(L+u+12)$. The error is the fraction of the entire input cube on which its label disagrees with the target. It is at most $\varepsilon$.
* The sum of the numbers of leaves entering the fits is at most $rs^r$. The finite entry bound holds for the fit on **every restriction**. This is an entry count. It does not model individual instructions, memory access costs or the bit complexity of field arithmetic.

| Part of the argument | Start in Lean |
| --- | --- |
| Minority probability, total influence and pruning | [FitInfluence](../barrier/lean/Direct/FitInfluence.lean) · [FitPrune](../barrier/lean/Direct/FitPrune.lean) |
| Counting restrictions and encoding a phase | [FitCode](../barrier/lean/Direct/FitCode.lean) · [FitPhase](../barrier/lean/Direct/FitPhase.lean) · [FitSearchBound](../barrier/lean/Direct/FitSearchBound.lean) |
| Choosing a tree on a table and optimizing the leaf allocation | [FitOpt](../barrier/lean/Direct/FitOpt.lean) · [FitOne](../barrier/lean/Direct/FitOne.lean) |
| Estimation on the whole cube | [FitDisc](../barrier/lean/Direct/FitDisc.lean) · [FitField](../barrier/lean/Direct/FitField.lean) · [FitFieldExist](../barrier/lean/Direct/FitFieldExist.lean) |
| Composition, numerical plan and finite guarantee | [FitMulti](../barrier/lean/Direct/FitMulti.lean) · [FitSettings](../barrier/lean/Direct/FitSettings.lean) · [FitReady](../barrier/lean/Direct/FitReady.lean) · [FitFinite](../barrier/lean/Direct/FitFinite.lean) |

The field sampler can run with supplied operations, coordinate indexing and a bit character. Existence of the field and the character uses classical choice. The finite theorem has no unproved problem-specific premise. It applies to nonmonotone targets as well. The query saving of at most $(n+1)s$ calls is proved separately in the paper for a procedure **given** the increasing-target promise.

The asymptotic cost, sample-only and random-edge versions, the particular lower bounds, the path description theorem and the entropy appendix have mathematical proofs in the paper. Lean does not verify all of these or the equivalence of the Python and Lean implementations.

## Replay and tests

From this directory use the [pinned Lean project](../barrier/lean/) and its Lean 4.19.0 toolchain.

```bash
cd ../barrier/lean
lake build Barrier Direct Profile
lake env lean -DwarningAsError=true FitAcceptance.lean
lake env lean -DwarningAsError=true --run Replay.lean all
python3 -B reject_changes.py
```

The workflow at [the checked revision](https://github.com/nazeeh111/open-mathematics/blob/f9eaaa1410993f6dc4b13fb7f0166ecf7af51a82/.github/workflows/verify-23.yml) gives the full environment and commands. Totals below refer to that revision. Later work may add declarations.

* The Linux job replayed 13,435 safe declarations from 858 project modules. It excluded 9,194 unsafe or partial compiler declarations. These are whole-project counts.
* This work adds 26 proof modules. The log includes all 102 named results of the new development. Each of the seven independently stated results reports only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` or added problem-specific axiom.
* The negative checks rejected all 431 changed statements. Each of the 15 changes for this learner produced a type mismatch. They include wrong leaf and depth bounds, a changed phase count and a tightened sample bound. Such rejections check that the test is sensitive to a changed claim. They do not establish the converse of the claim.
* [Ten Python suites](code/) ran on Linux, with expected transcripts. We compared all 54 files of proof, code, transcripts and tree data in that verification change with the corresponding publication files.

For a direct execution of the fitted Lean program on all 256 three-bit functions, run the following after the build. The complete cube supplies the sample. This extra test runs locally and can take substantially longer than an individual typecheck.

```bash
lake env lean -DwarningAsError=true ../../precision/code/FitSmoke.lean
```

[FitSmoke.lean](code/FitSmoke.lean) first returns six leaves for majority and eight for parity, both at depth three with zero errors. All 256 functions then give fresh exact trees with at most eight leaves and depth at most three. The test is separate from the universal theorem.

## The manuscript

From this directory run `python3 -B package_preprint.py`. The one-file archive contains the complete LaTeX source, including the eight figures and references. The script checks the member list, extracts the archive twice and runs three passes of pdfLaTeX with shell escape disabled in each clean directory. It checks the rendered title, author and abstract when `pdftotext` is available. The builds agreed byte for byte on TeX Live 2026.

We inspected the rendered pages, corrected label placement in the grouped-votes figure, kept the two main theorems together and checked the final layout. The PDF has 32 pages, 110 internal links, nine distinct external reference targets and 25 embedded fonts. Toolchain changes can change the bytes.

| File | SHA-256 |
| --- | --- |
| [precision.tex](precision.tex) | `cb7d620ccb9836fa3fef6ce67ed45e95bffb979b1e779913a82c52845989b674` |
| [precision.pdf](precision.pdf) | `afef1c6a14d3b7d6c9c98c0d398e48bab59bc8b4532f8ef135a2da9b93c40cf5` |
| [precision.tar.gz](precision.tar.gz) | `adcf54cc46d9ef284844c18e550be81aac7ddd6464ff9e5b52745ab4ab61be4f` |

## Contributions and review

Nazeeh Abdul-Hadi selected the problem, redirected the investigation to constructive monotone learning, specified the exact query and output requirements and requested independent checking, formalization and illustrated publication. Codex developed the algorithms, proofs, Lean formalization, executable checks and illustrations. Independent AI readers checked the quantitative arguments and the boundary between the results. Review prompted explicit treatment of the increasing-target promise, the unateness hypothesis in Section 6 and the cost of reading a rational accuracy parameter. [The literature record](../gate-rank/literature.md) gives the comparisons with earlier work.

This is an unrefereed research manuscript. This workflow did not submit it to arXiv or to a journal.
