# Verification, scope and contributions

[Paper](tradeoff.pdf) · [Source](tradeoff.tex) · [arXiv bundle](tradeoff.tar.gz) · [Independent Lean statements](../barrier/lean/ExplainAcceptance.lean) · [Clean Linux run](https://github.com/nazeeh111/open-mathematics/actions/runs/50643133661/job/156267635985)

## Check against the learning question

[Blanc, Lange, Qiao and Tan, Open Problem 1](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf) permits weakly proper output. [Molei Wang, Theorem 1.1 and Appendix B](https://github.com/Lixiaoyiao/learning-theory-lean/blob/cb1a551860214020d9894b7d89ecf31aeef668ca/papers/09_cost_of_returning_decision_tree.pdf) is the prior conditional resolution under RGCH. The [prior-work record](../prior/) covers the two public versions, finite replay and the implication for SAT. The [separate mixed-depth audit](../direct/literature.md) addresses the positive result often confused with this question.

The clock covers writing every node of the tree. Every membership query is answered on the actual function using the supplied descriptions, with no restriction on the dependence of later queries on earlier responses. The error is measured under the uniform distribution at $1/s$ with $s=4^t$. On a satisfiable instance a solution gives the promised tree. A learner is required to work only on those inputs. Off the promise the simulation has a clock and accepts only a verified clique. Conditional on a good learned tree a uniform mask fixing works with probability at least $3/4$. Combined with learning success $2/3$, two independent trials give success at least $3/4$. Only the separate decision gap requires an algorithm to distinguish two kinds of inputs. The paper gives a self-reduction to one-sided search for that gap.

The sharp bounds are uniform across a promised class. They do not assert equal difficulty for every choice of $(n,t,B)$. A single positive term can be easy even when $A$ is large. The leading tree coefficient concerns growing $A$ with vanishing relative intersections. The description includes both the supplied binary polynomial and the term list. A fixed uniform polynomial bit-cost bound includes every evaluation of a returned program. Otherwise it could postpone the search until evaluation time.

## Provenance of the arguments

* The core instance in Section 5 uses Wang’s original positions, buckets, records and verification of components. In particular equation (5) on page 17 gives $T\ell R(R^3+w)=O(P/R^{12})$ using $w=o(R)$. The coarser width statement of Theorem B.1 alone would be insufficient for the sharp constant. His Lemma B.6 recovers a solution from the marker cover. The use of both comparison endpoints also occurs on page 73.
* The construction for unambiguous certificates in [Göös, Section 4](https://eccc.weizmann.ac.il/report/2015/012/download#page=5) assigns a line at an incident point. See also [Ben-David, Hatami and Tal, Section 4.3](https://doi.org/10.4230/LIPIcs.ITCS.2017.28). Here the selected slots, tournament choices, two address lengths and local conditional expectations give many different extensions while bounding the total number of negative literals.
* [Blanc, Koch, Lange and Tan](https://doi.org/10.1145/3519935.3519993) ask for a certificate at a specified input. [Kayal and coauthors, proof of Lemma 50](https://arxiv.org/pdf/2609.26757v1#page=27), use polynomials nonzero at a designated point and zero across the opposite label. This paper allows the algorithm to choose the label and position. It charges all erroneous support mass under the original uniform law. [Lasoń’s theorem](https://doi.org/10.37236/481) supplies the more general context for the maximal coefficient observation.
* The literature checks also covered black-box monomial enumeration, explanations of decision trees, random tournaments, sparse polynomials, unambiguous DNFs and public proper-learning discussions. See the [search record](../direct/literature.md). The search found no earlier report of the stated description thresholds or the retained-point evaluation bound. Coverage of public sources is incomplete.

## Lean 4 verification

The [verification commit](https://github.com/nazeeh111/open-mathematics/commit/2316e0bd8fd208547bafaeee5fa541df0ac00f0d) pins the inputs for the [workflow](https://github.com/nazeeh111/open-mathematics/blob/2316e0bd8fd208547bafaeee5fa541df0ac00f0d/.github/workflows/verify-23.yml). It uses Lean 4.19 with the project mathlib revision. The kernel replay accepted 5,894 safe declarations in 306 project modules and excluded 4,425 unsafe or partial compiler declarations. The only transitive axioms were `propext`, `Quot.sound` and `Classical.choice`. The description project contributes 45 modules and checks 129 named theorems. All 14 new negative controls and 106 in total were rejected as intended. The six finite outputs also reproduced on Linux.

* [Top coefficients](../barrier/lean/Direct/ExplainTop.lean), [counting](../barrier/lean/Direct/ExplainFill.lean), [overlap hypotheses](../barrier/lean/Direct/ExplainThin.lean), [outside pins](../barrier/lean/Direct/ExplainClear.lean), [planting one term](../barrier/lean/Direct/ExplainAlone.lean), [disjoint events](../barrier/lean/Direct/ExplainForce.lean), [leakage](../barrier/lean/Direct/ExplainLeak.lean) and [recovery](../barrier/lean/Direct/ExplainHit.lean) prove the finite estimate for both labels and any field, with arbitrary mask. The formal bound uses at most two missed terms at the original accuracy. The sharper balanced-mask observation and sparse example are in the written argument.
* [Differences](../barrier/lean/Direct/ExplainDelta.lean), [detection](../barrier/lean/Direct/ExplainScan.lean), [frequency](../barrier/lean/Direct/ExplainFrequency.lean), and [single scan](../barrier/lean/Direct/ExplainSingle.lean) give a simpler alternative test of each variable. [Search by bisection](../barrier/lean/Direct/ExplainBisect.lean), the [round](../barrier/lean/Direct/ExplainRound.lean), [retained points](../barrier/lean/Direct/ExplainReuse.lean), [drift](../barrier/lean/Direct/ExplainDrift.lean), [epochs](../barrier/lean/Direct/ExplainEpoch.lean) and [failure probability](../barrier/lean/Direct/ExplainWalk.lean) verify the faster search. The formal algorithm is a recurrence for exact finite expectations over Boolean points. After $l$ epochs, $2^l$ times the failure probability is at most the raw dimension. The oracle-call accounting, bit costs, hidden-characteristic reruns and query lower bound are written proofs.
* [Conditional counting](../barrier/lean/Direct/ExplainPins.lean) proves that a finite avoiding-sequence sum below the number of possible draws gives a short positive-coordinate hit. [Greedy eliminations](../barrier/lean/Direct/ExplainPopular.lean), [blocks](../barrier/lean/Direct/ExplainBlocks.lean), [tail](../barrier/lean/Direct/ExplainTail.lean), [85 survivors](../barrier/lean/Direct/ExplainSurvivors.lean), [adaptive exposure](../barrier/lean/Direct/ExplainExposure.lean) and [six-term estimate](../barrier/lean/Direct/ExplainNarrow.lean) check counting steps. The leading constants, real exponential estimates, optimization and integration into the learners are proved in the text.
* [Incidence averages](../barrier/lean/Direct/ExplainLoads.lean), [local tests](../barrier/lean/Direct/ExplainPlane.lean), [weighted loads](../barrier/lean/Direct/ExplainSigned.lean), [robust recovery](../barrier/lean/Direct/ExplainRobust.lean) and [signed path](../barrier/lean/Direct/ExplainPath.lean) check the transfer from explicit local conditions to a marker cover. The hypotheses describe which local sets are avoided, how bits are charged and the sizes and signs of the available extensions. The proof that the projective plane, tournament and suffix algorithms meet those hypotheses at the stated parameters is a written proof. The [auxiliary color lemma](../barrier/lean/Direct/ExplainSeparated.lean) concerns an earlier padding option, separate from the final local construction.
* No theorem in this development proves the computational hypothesis. The asymptotic clique reduction, hard family, imported Wang lemmas and full complexity bounds are outside the kernel claims here.

Reproduce the Lean checks from the problem directory after installing the pinned dependencies.

~~~sh
cd barrier/lean
lake build Barrier Direct Profile
lake env lean -DwarningAsError=true ExplainAcceptance.lean
lake env lean -DwarningAsError=true --run Replay.lean all
python3 -BO reject_changes.py
~~~


## Reproducible finite tests

Run from this directory. The scripts use Python 3.10+ and the standard library.

~~~sh
set -eu
for check in walk projection plane upper scales boundary
do
    python3 -BO "code/$check.py" | cmp - "code/$check.json"
done
python3 -B package_preprint.py
~~~

* [Search](code/walk.py) integrates the exact transition probabilities of a round over all 65,535 nonzero binary tables on three raw bits and one auxiliary bit. It covers 6,560 nonzero ternary tables and 255 nonzero Boolean tables evaluated over the integers on two raw bits and one auxiliary bit. In a Boolean-cell example with degree 5 in characteristic three and 11 in characteristic zero, the degree-capped integer run alone missed the correct frontier on all 40 tapes. The recorded comparisons included a multiple of three each time. The reruns returned valid supports. The separate oracle tests used 303,149 evaluations on 60 targets.
* [Projection](code/projection.py) uses symmetry of private positive tails to check 2,045 profiles representing 494,889,092 coordinate sets on a 34-bit raw example. It checks 473,250 inequalities across both labels, the integers and two finite fields. It also tests a sparse output where only one maximal raw support qualifies.
* [Projective plane](code/plane.py) constructs a small plane over two elements. It tests all 1,540 pairs of local guards for conflict, every pair of point locations for the load argument, encodes addresses with one zero per digit, and checks invalid encodings. Disjoint interval arithmetic represents 14,680,064 terms of width 32,768. The example uses private suffixes to make the support and coverage checks transparent. It does not have the asymptotic dimension budget. An independent overlapping pool test compares exact conditional scores with brute force in seven cases, then verifies the intersection and coverage requirements.
* [Tree construction](code/upper.py) builds a 14,884-leaf tree and checks its output against the binary polynomial on each whole leaf, accounting for all $2^{122}$ assignments. It compares restriction costs against direct truth tables on all three-bit functions and four depth budgets. It also computes an adaptive six-term survival probability exactly.
* [Scale checks](code/scales.py) use integer parameter arithmetic for four cases up to $J=576$. They check a stronger finite intersection cutoff in those examples. These are checks of sizes and inequalities, without constructing the graphs. A control at $z=8$ breaks the line-load inequality if one factor of $z$ is omitted. Separate ratios illustrate the shrinking overhead of the suffix digits.
* [Boundary checks](code/boundary.py) test the pinning algorithm at $A=33/28$, the weighted leakage calculation, sixteen dyadic choices of the tree cutoff, and the sparse unbalanced mask example with precisely one leaking point among $2^{18}$.

## Article and credit

Two clean extractions of the one-file source bundle reproduced the same 26-page PDF byte for byte. All pages were rendered and inspected individually. The PDF checks covered the 21 embedded fonts, 99 internal links, 11 external links and the metadata. The [packaging script](package_preprint.py) records how to rebuild the article. The PDF SHA-256 is `5e15ec173d44a364640635689be405227c1d42769c49d7c4759aa8da5abbcee4`.

Nazeeh Abdul-Hadi chose the problem, set the model and verification requirements, and directed the continuing investigation and publication. Codex developed the new arguments, tests, formal proofs and draft. Independent internal AI readings covered the base terms, leakage, oracle costs, deterministic choices, leading constants and assembled paper. Reviews identified an ambiguity about the evaluation costs of returned programs and a missing factor in an intermediate line-load bound. The final statement bounds evaluation on every Boolean input. The final slot count includes $z^2$, and the group scale varies with $J/z$. A fresh reading checked the revised estimates against Wang's register formula. These checks are internal. No external peer review or arXiv submission is claimed.
