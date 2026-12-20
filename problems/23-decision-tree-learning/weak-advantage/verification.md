# Verification of the weak prediction result

[Paper](weak.pdf) · [Theorem statements checked in Lean](../barrier/lean/WeakAcceptance.lean) · [Verification revision](https://github.com/nazeeh111/open-mathematics/tree/48a89ad4bb5f592c3caa46e3488815b5ec7df774/problems/23-decision-tree-learning) · [Linux replay](https://github.com/nazeeh111/open-mathematics/actions/runs/50509134640/job/155849280329)

## From the original question to this result

[Blanc, Lange, Qiao and Tan](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf) allow arbitrary membership queries and any explicit decision tree written within the polynomial clock. [Wang’s Theorem 1.1 and Appendix B](https://github.com/Lixiaoyiao/learning-theory-lean/blob/cb1a551860214020d9894b7d89ecf31aeef668ca/papers/09_cost_of_returning_decision_tree.pdf) already give the conditional barrier at error $1/s$. The separate [prior-work audit](../prior/) describes the hypotheses and the independent replay of his finite argument.

Wang's Theorem D.1 implies a constant-fraction solver for satisfiable binary constraint systems from a polynomial-time learner achieving a fixed error below one half. His Theorem T.4 treats gates on parities in a reduction at much smaller error. Theorem 1.1 of this manuscript extends the **approximation implication** to much smaller advantage, additional target promises, affine outputs and a local task. Both exclusions in Corollary 1.2 are conditional. The two constraints on the time and the attainable fraction are different. This argument does not transfer the exact grid-clique hypothesis to constant error.

The constructed oracle is fixed before the first adaptive query. The source solution is only needed for the existence of an ordinary depth-$D$ tree. With $s=2^D$ and $\varepsilon=1/2-\nu$, the requested polynomial clock becomes $2^{O(D)}$. The transfer uses no hidden restriction on the learner's output size. Hypotheses are followed at fresh uniform inputs. A corrupt or slow return off the promise is stopped at the same clock. The final check is on every original relation, and only an assignment meeting the specified fraction is accepted.

## What the proof checker establishes

Lean 4.19.0 and the pinned mathlib revision were used for the finite results. The Linux job at the linked revision replayed 4,610 safe declarations across 215 project modules and audited all their transitive axioms. Those totals include the earlier work. Only propositional extensionality, classical choice and quotient soundness occurred. The [kernel replay](../barrier/lean/Replay.lean) checks 56 named results in the nine new modules. The [negative controls](../barrier/lean/reject_changes.py) include six changes to the new consumer, covering the marking allowance, character estimates, product loss, error factor and packing cutoff. All 63 controls passed in the checked workflow. Unsafe and partial compiler entries are excluded from the kernel count. The counts follow from the GitHub check annotations and the verified scripts, including the three cases in the first loop.

| Manuscript | Lean coverage |
| --- | --- |
| Lemmas 4.1 and 6.1, Proposition 6.2 | [Packing](../barrier/lean/Direct/WeakPacking.lean) proves the finite report budget, a disjoint subfamily from the intersection bound and the count of distinct tags when matched patterns have disjoint supports. |
| Lemma 5.1 | [Inner product](../barrier/lean/Direct/WeakInner.lean) bounds the unnormalized signed sum on the solutions of any list of affine equations. [Transform](../barrier/lean/Direct/WeakTransform.lean) independently proves the bound for a translated linear image with an arbitrary affine prediction on the parameter space. |
| Conditioning and marking | [Marking](../barrier/lean/Direct/WeakMark.lean) bounds the total number marked. [Projection](../barrier/lean/Direct/WeakProjection.lean) proves the codimension increment identity by rank-nullity. [Flatness](../barrier/lean/Direct/WeakFlat.lean) combines them with the character bound, giving the same marking for every translate, every nonempty subset of unmarked blocks and every affine label. |
| Lemma 5.3 and Proposition 6.2 | [Moments](../barrier/lean/Direct/WeakMoment.lean) proves the weighted expansion on disjoint rows. [Joint contraction](../barrier/lean/Direct/WeakJoint.lean) bounds the signed sum using the slot character bounds and conditional tag bound as explicit inputs. The [consumer](../barrier/lean/WeakAcceptance.lean) specializes the factor to $(1-1/(4\cdot2^W))^{\lvert J\rvert}$ under the width inequality. |
| Proposition 8.2 | [Averaging](../barrier/lean/Direct/WeakAverage.lean) proves the primary-bit calculation, the error to correlation conversion and the arithmetic bound for useful mass. |

The Lean results are finite lemmas. In particular the application assigning disjoint rows to missed patterns and applying the two affine calculations in different orders is in the manuscript. The random sampling and rounding, complete target and depth analysis, exception tail, address construction, transcript analysis, asymptotics and running times use paper proofs. No complexity conjecture is a Lean axiom.

## Reproduction

Use Python 3.10 or newer in this directory. These checks use exact integers and rational numbers. The saved results are recomputed before comparison, including under optimized Python.

```sh
python3 -BO code/affine.py --check
python3 -BO code/target.py --check
python3 -B package_preprint.py
```

* [Affine checks](code/affine.py) cover all 307 nonempty affine subspaces in four raw bits and all 16 linear phases. Adding a constant only changes the sign. The marking test visits 11,051 directions of codimension at most two in eight bits and 14,721 terminal paths. Among the 6,545 joint laws of two bits with denominator 32, 121 meet the stated character bounds with $\lambda=1/4$. Their worst product moment is $21/32$.
* In the [dependent example](code/affine.json) fixing a marked block makes one primary bit a pivot. For the two values of the other bit the mean product of the two slot signs is $1/128$ and zero, respectively. A calculation assuming independence would give $1/256$ both times. The same example includes an affine label and a tag block constrained to equal a slot block.
* [Target checks](code/target.py) cover all 65,536 masks and all covers in a small two-copy disequality instance with a length-four binary repetition code. All 53,361 forbidden patterns have at least two selected witnesses. Summing private tags once per pattern would give a wrong coefficient vector for every one of the 256 comparison outcomes tested. The six-marker test covers all 32,768 tournaments. These small systems exercise the local rules independently of the asymptotic code and scale choices.
* [Transfer checks](code/target.json) include all 65,536 inputs to eight two-form gates and an address regression. At $D=256,\eta=4$ an earlier choice of 12 address bits left 262,130 data positions outside every window. With the final 21-bit address every position lies in 384 or 385 windows. The test concerns the window calculation alone.

The one-file [source archive](weak.tar.gz) contains its own bibliography. Two clean extractions built identical PDFs with TeX Live 2026. All 18 rendered pages were inspected. The structural checks verified title, author, abstract, 24 embedded fonts, 69 internal links and ten linked references.

## Credit and review

Nazeeh Abdul-Hadi selected the problem, specified the uniform-query and weakly proper requirements, directed the continued work, and set the verification and release requirements. Codex developed the mathematical extension, tests, formal proofs and manuscript. Three bounded readings in separate AI contexts covered construction and rounding, affine extraction, and the end-to-end probability and complexity claims. One reading supplied the dependent test case. Another prompted the dependence of the address length on $\eta$, an explicit requirement for every supplied valid list, truth-table gate semantics and clarification of the bounded-input case. These are internal checks. The manuscript has not been peer reviewed.
