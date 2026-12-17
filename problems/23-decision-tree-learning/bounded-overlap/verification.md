# Verification of the overlap results

[Manuscript](overlap.pdf) · [All test files](code/) · [Lean statement](../barrier/lean/OverlapAcceptance.lean) · [Clean Linux run](https://github.com/nazeeh111/open-mathematics/actions/runs/50022296438/job/154198557980)

## Original statement and prior solution

[Open Problem 1 of Blanc, Lange, Qiao and Tan](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf) asks for success at least two thirds on each realizable target. A learner can ask for any label, adaptively. Only the final error is evaluated on independent uniform bits. Page 2 permits weakly proper output with arbitrarily many leaves within the running time.

[Molei Wang’s preprint, version 2](https://github.com/Lixiaoyiao/learning-theory-lean/blob/cb1a551860214020d9894b7d89ecf31aeef668ca/papers/09_cost_of_returning_decision_tree.pdf) already supplies the conditional answer. His Theorem E.1 addresses small log inverse error, narrow ordinary DNF and dimension close to log size. His Appendix D has a fixed-error implication under a separate assumption about a gap problem. See the [replay of the earlier solution](../prior/) and the [source comparison](../direct/literature.md). The new claims concern the overlap parameter and simultaneous restrictions. We make no claim of a first resolution of the general question or of unconditional computational hardness.

Corollary 8.3 takes $w=D,t=1,\delta=1$. Every satisfying source instance on a good layout gives a balanced Boolean target with an ordinary tree of depth at most $D$ and at most $2^D=n=s$ leaves. Corollary 8.2 enforces the hypothetical polynomial clock even on off-promise trials. Every possible membership query, including an inconsistent set of pairwise comparisons, is evaluated on the same fixed target. A successful explicit global hypothesis has a short part that supplies a cover. The algorithm scans these candidates without testing hypothesis accuracy, decodes the cover and verifies the assignment. It never accepts an unsatisfiable source. The proof uses one common good draw followed by three independent tapes. Its success bound is $(7/8)(1-(3/8)^3)=3395/4096>2/3$.

## Lean 4 scope

The [verification commit](https://github.com/nazeeh111/open-mathematics/tree/1ec2fdcfa04f144d557abacef444f8a360799dec/problems/23-decision-tree-learning) pins the tested sources. The clean Linux run used Lean and mathlib 4.19.0. The kernel replay checked **4,147 safe declarations across 191 project modules**, counting the entire development. It excluded 3,542 unsafe or partial compiler entries. Transitive axioms of the checked declarations were limited to propositional extensionality, classical choice and the quotient soundness axiom. The replay includes 28 named endpoints in the new namespace. All 45 negative controls were rejected. No problem-specific axiom or placeholder proof is used.

| Files in [the Lean directory](../barrier/lean/Direct/) | Content checked |
| --- | --- |
| [OverlapProducts](../barrier/lean/Direct/OverlapProducts.lean) | For any readout, a nonzero mixed difference forces a common corner whose true terms cover the block. Binary degree is at most $tw$. |
| [OverlapCoins](../barrier/lean/Direct/OverlapCoins.lean) and [OverlapCharge](../barrier/lean/Direct/OverlapCharge.lean) | Finite color counts, patching several witnesses, unique credit per term per color and the $tw^2$ bound. |
| [OverlapRates](../barrier/lean/Direct/OverlapRates.lean) and [OverlapPrice](../barrier/lean/Direct/OverlapPrice.lean) | Exact integer comparison with the optimizing geometric probability, including the width-one edge case. |
| [OverlapPath](../barrier/lean/Direct/OverlapPath.lean) | A path yields disjoint blocks with full differences at a common completion. It accounts for the actual number of bits in each block. |
| [OverlapProgram](../barrier/lean/Direct/OverlapProgram.lean) and [OverlapLearn](../barrier/lean/Direct/OverlapLearn.lean) | The capped program obtains a tree from queries. Its depth, leaf count and query limit hold on every table. Exactness holds on at least three quarters of the fair tables for every hidden model. |
| [OverlapEdit](../barrier/lean/Direct/OverlapEdit.lean) | The ambient edit bound on a union of subcubes and an equality example for every dimension. |

The consumer [OverlapAcceptance.lean](../barrier/lean/OverlapAcceptance.lean) states the requirements using indexed finite terms. It quantifies over the query program before specifying the hidden target, term count, patterns, or readout. The budget floors the full product $tC_w$. Controls include weakening the width and overlap promises, reducing the cap or the query limit, asserting certainty instead of three quarters, and removing the exception set from the edit estimate.

The formalization covers the finite randomized procedure using classical selections of finite objects. Efficient implementation of those choices, deterministic Walsh recovery, general bit complexity, the limiting constant and its sharpness construction, the new code and the asymptotic hardness arguments remain paper proofs. The larger project includes separate formalizations of earlier finite reductions. These do not amount to a formal proof of Theorem 1.3 or 1.6.

## Reproduce the evidence

From this folder use Python 3.10 or later. Run each file without arguments to compare its recomputed certificate to the committed JSON.

```sh
python3 -BO code/learn.py
python3 -BO code/blocks.py
python3 -BO code/arrays.py
python3 -BO code/transfer.py
python3 -B package_preprint.py
```

* [learn.py](code/learn.py) implements the sampled difference method. It takes no representation of the target. The six seeded cases include the empty cube and exercise every input label of each returned explicit tree. The default learning call uses system randomness.
* [blocks.py](code/blocks.py) enumerates 5,137 distinct-term families on three bits of width and overlap at most two. It checks 97,603 pairs of families and positive-dimensional faces by an independent test on the fibers of the term vector. It also tests 123,039 color tables and a 12-bit example for which the whole-block learner writes 2,112 leaves.
* [arrays.py](code/arrays.py) works over the field of order eight. The polynomial image has dimension 136. The 1,152 line checks have rank 496 on 640 field coordinates. All 5,610 repair identities for 101 erasure sets are checked against the full 144-dimensional space defined by the checks. A separate field-of-order-64 example tests recovery through two evaluation codes with a whole right vertex missing. It uses all translations and a repetition inner code. These small instances check components, without claiming to instantiate the asymptotic scales.
* [transfer.py](code/transfer.py) tests exact mass compensation, multiple chunks, 1,024 extensions of pivot choices and the two-copy selector. For each of three examples, every one of 65,536 prediction sets on four variables is tested against the largest qualifying union. In the third, omitting the exceptional mass fails in 1,764 cases.

With the pinned toolchain installed, the following commands check the Lean consumer and replay the project. The [verification workflow](https://github.com/nazeeh111/open-mathematics/blob/1ec2fdcfa04f144d557abacef444f8a360799dec/.github/workflows/verify-23.yml) also runs every earlier consumer and the certificate suites.

```sh
cd ../barrier/lean
lake exe cache get
lake build Barrier Direct Profile
lake env lean -DwarningAsError=true OverlapAcceptance.lean
lake env lean -DwarningAsError=true --run Replay.lean all
lake env lean -DwarningAsError=true --run Smoke.lean
python3 -BO reject_changes.py
```

[package_preprint.py](package_preprint.py) builds twice from the one-file arXiv archive, using three pdfLaTeX passes in each clean directory and rejecting different PDFs or layout and reference warnings. The checked edition used TeX Live 2026. Each of the 26 rendered pages was visually inspected. A separate PDF check found 102 internal links, 15 cited references, 15 distinct external destinations and 22 embedded fonts. The SHA-256 of [overlap.pdf](overlap.pdf) is `4b652724226a0939f563e598c5d9a65043bb6241e5ab37f1a486fbe7f95fb4f9`. No arXiv submission is made by this build.

## Review and contributions

Five bounded, fresh-context AI readings separately examined the upper theorem, erasure code, transfer, parameter calibration and revised enumeration and finite statements. The reviews prompted an explicit eventual requirement on $t$ for parity, a stronger subcube enumeration, and replacement of a small union test with a full four-bit enumeration. The estimate for ambient prescriptions was then sharpened and checked in Lean. These are internal checks. No external peer review is claimed.

Nazeeh Abdul-Hadi selected the problem, specified the weakly proper uniform-query model, directed the continuation from the existing proof and requested adversarial testing, formalization and publication. Codex developed the new arguments, drafted the text and code, and carried out the checks and release work. The cited prior results retain their original attribution.
