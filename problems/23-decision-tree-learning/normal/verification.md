# Verification and provenance

## The precise question

[Blanc, Lange, Qiao and Tan, Open Problem 1, pp. 5619–5620](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf) allow queries anywhere on the Boolean cube. Uniformity applies to the prediction error. The unknown target must have an exact tree with at most $s$ leaves. An explicit larger output tree is allowed. The required success probability is at least two thirds. No off-promise success is assumed.

[Molei Wang's preprint](https://github.com/Lixiaoyiao/learning-theory-lean/blob/cb1a551860214020d9894b7d89ecf31aeef668ca/papers/09_cost_of_returning_decision_tree.pdf) already proves a conditional obstruction. Theorem 1.1 and Appendix B suffice. See the [argument, chronology, replay and exclusions](../prior/). Applying Theorem B.1 to arity three already gives the $2^{O(m/\log m)}$ SAT consequence. Appendix T covers formulas of a prescribed polarity and local certificates. A selector also lets one address a free choice of polarity with his reduction. Our refinements concern simultaneous side information, the depth and width promises, costs as functions of those parameters, error, and what one can infer from membership access.

The [check of the ICML 2026 mixed-depth claim](../direct/mixed-depth.md) is independent of this hardness argument. The comparator has mean depth below 2.782, the restricted mean exceeds 103145, and the violation survives resampling a uniform bit. That calculation limits a particular proposed proof route. For the reduction allowing unrestricted targets see [the earlier paper](../profile/) and for the surrounding literature see [the source record](../direct/literature.md).

## How the hardness argument uses the promise

1. Build the position blocks, random parity measurements, common table, cover instance, and public oracle before the first query. There is an answer to every string. A satisfying assignment gives a cover and thus a small realizing tree on every draw. The simulator never needs that assignment to answer queries.
2. Work on one good draw. Equalities on sampled positions give a small set of centers. The erasure maps, code checks, parity measurements and predicate failures have explicit witnesses. Every coordinate used in a chosen test brings along the paths needed to certify its value. Taking a basis alone would leave a gap. The rank event holds for all subspaces before seeing the learner's pins or transcript.
3. A short set of pivots or pins that misses an element admits edits forcing the opposite prediction outside a common exceptional set. In a graph part the nonpivots are free uniform bits. Pivot functions can depend on all those bits. For overlapping clauses, many initial points can map to one error. The proof charges them using the actual family of edited coordinate sets. It does not sum overlapping masses as if the clauses were disjoint.
4. In the selector problem the supplied formula describes $A$, while the target is $A\oplus z$. With a DNF for the target itself, a learner able to choose DNF output could just copy it. For the first task the learner must instead return a tree, a listed graph partition, or the opposite formula type. The local task uses a uniform anchor. The biased-completion theorem includes a typical-anchor condition and a bound on conditional one-bit probabilities.
5. Enforce the clock on every run and discard invalid syntax, timeouts and unverified candidates. On a good draw a successful prediction gives a cover and then a satisfying assignment. Checking that assignment makes acceptance one-sided, including on inputs on which the learner's promise fails. The tree budget is a bound on the answer the learner can physically write. The error and success quantifiers are unchanged by padding.

The independent finite large-arity reduction uses a single layer. For any fixed exponent $d$ it allows up to $m^3$ predicates with at most $a$ input bits each, $a^3\ge m$. For all sufficiently large $m$ the dimension $n$ has $\log n=O(m/\log m)$. On at least $7/8$ of the draws, **every** tree of at most $n^d$ leaves with uniform error at most $1/n$ yields a solution on a satisfiable instance. The decoded list has at most $n$ candidates per leaf. Two independent learner tapes on the same oracle give success at least $(7/8)(1-1/9)=7/9$. The general conditional conclusion requires only one of the stated source hypotheses. Neither classical ETH nor an unproved Lean axiom about satisfiability is used.

## One input versus all inputs

[McMullen and Shearer](https://people.math.harvard.edu/~ctm/papers/home/text/papers/implicants/implicants.pdf) give the $2^m-1$ ceiling for a DNF with $m$ terms. [Sloan, Szörényi and Turán](https://doi.org/10.1137/050632026) characterize equality. A depth-$d$ tree can represent either label by at most $2^{d-1}$ terms when $d\ge1$. This explains the classical unweighted specialization. [De Colnet and Marquis](https://doi.org/10.24963/ijcai.2022/358) study enumeration in terms of the output size for decision-DNNF input. Here the polynomial listing algorithm starts from the binary polynomial and truncates by width.

For a specified label and preferred input, charge $z$ for each matching pin and $v$ for each disagreeing pin, where $z>0$ and $0\le v\le z$. Take the product on each prime and sum. The exact maximum over nonconstant depth-at-most-$d$ targets is

$$
 M_1=z,\qquad M_{d+1}=\max\{M_d+z,\ M_d^2+(z+v)M_d\}.
$$

Shared variables matter. If the two children compute $a\land b$ and $a\land c$, the mass at $z=v=1/2$ of the positive primes omitting the root is $1/8$. The product of the unrestricted child weights is only $1/16$. The proof first fixes a prime of one child and pays for the remaining pins in the **restriction** of the other.

[Audemard, Bellart, Bounia, Koriche, Lagniez and Marquis](https://doi.org/10.1016/j.datak.2022.102088) give the sequence $s_1=1$, $s_{d+1}=s_d(s_d+1)$ and a complete-tree construction in their [proof, equations (3)–(4), pp. 40–41](https://www.cril.univ-artois.fr/~marquis/audemard-bellart-bounia-koriche-lagniez-marquis-DKE22.pdf#page=40). At $(z,v)=(1,0)$ that sequence is exactly the largest number of sufficient reasons for one prediction. This includes the complete-tree example at a preferred input where all bottom literals give the same answer. The source's [Proposition 1, p. 12](https://www.cril.univ-artois.fr/~marquis/audemard-bellart-bounia-koriche-lagniez-marquis-DKE22.pdf#page=12) uses a single tree and a lower bound at **every** input. The product in the proof can combine child reasons at an input only if the two predictions agree there. This is a different condition from the chosen branch being positive. The publisher's displayed proposition, the author PDF and the proof equations were checked directly.

Averaging uses $(1/2,1/2)$ since the chance of satisfying a given prime $P$ is $2^{-|P|}$. At depth $d\ge3$ the two labels together give a mean at most $2^{2^{d-2}}$. Adding one to this upper bound still gives at most $(3/2)^{2^{d-1}}$. This excludes even the rounded-down simultaneous lower bound for $n=2^d-1$, for every tree of the stated depth. The complete tree with seven different internal variables and positive bottom literals has the following counts.

| Reasons for the prediction | 1 | 2 | 3 | 4 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Inputs | 32 | 48 | 16 | 16 | 16 |

The mean is $21/8$. The proposed simultaneous bound is five. The proof and checks use inclusion-minimal certificates, which can have different sizes.

## Formal verification

The [Linux job](https://github.com/nazeeh111/open-mathematics/actions/runs/49987949208/job/154084424900) compiled [verification revision 2f19f493](https://github.com/nazeeh111/open-mathematics/tree/2f19f493e1ec2e23875a59b415f0318fe7f5b051/problems/23-decision-tree-learning). That revision contains the proofs, scripts, check data and the [verification workflow](https://github.com/nazeeh111/open-mathematics/blob/2f19f493e1ec2e23875a59b415f0318fe7f5b051/.github/workflows/verify-23.yml). The manuscript and packaging are published separately on the main branch. The job checked the following statements as independent consumers of the library.

| File in [the Lean project](../barrier/lean/) | Verified content |
| --- | --- |
| [NormalAcceptance](../barrier/lean/NormalAcceptance.lean) | The finite general-CNF consequence for adaptive normal-form output with the parameters of the earlier direct reduction. Success is at least $22/27$ under the stated premises on a learner and numbering. |
| [JointAcceptance](../barrier/lean/JointAcceptance.lean) | One balanced function with an unambiguous cover, the shallow-clause mass bound, and both $2^{qk}/4$ size lower bounds at error $2^{-q}$. The graph condition quantifies over every assignment of the free coordinates. |
| [PrimeAcceptance](../barrier/lean/PrimeAcceptance.lean) | The finite identification statement for a hidden unambiguous formula and the $2a$ branch bound using Boolean differences. |
| [WeightAcceptance](../barrier/lean/WeightAcceptance.lean) | The $(a+2)$ bound for arbitrary distinct indexed primes of either sign, the count through any width and a family of $a^a$ different width-$a$ primes. |
| [FlowAcceptance](../barrier/lean/FlowAcceptance.lean) | The nine-pin rules, score equation, cutoff, retained-layer bound, exact output and at most $2(t+1)(a+3)^t(2n+1)^9$ nonzero updates. Inputs of degree zero and width zero are included. |
| [DepthAcceptance](../barrier/lean/DepthAcceptance.lean) | The two-weight maximum with the preferred input normalized to all ones, both inequalities over arbitrary dimension, the finite prefix bound, matching address trees, the one-input maximum over arbitrary inputs, the mean bound and a full-unit gap before rounding. |
| [RankAcceptance](../barrier/lean/RankAcceptance.lean) | Uniform rank and compression, including a distance-based version and a separate construction supplying the linear code, repair and local consistency properties. |
| [PredicateAcceptance](../barrier/lean/PredicateAcceptance.lean) | Construction, decoding list length, simultaneous guarantee and two adaptive attempts under finite tapes for the large-arity theorem. |

The main learning implication is deliberately split into its finite mathematics and its running-time argument. The theorem quantifies over learners satisfying the target guarantee. It does not assume that such a learner exists. Oracle strategies, assignments, the explicit leaf cap and the uniform error numerator are formal. Choices of layouts, rankings and recovery maps can be classical. In particular, the rules in the flow proof use real weights. The sparse coefficient implementation, rational denominators, bit complexity, efficient Walsh recovery, asymptotic two-level reduction and hardness assumptions are paper arguments. The code examples do not supply proof premises.

Lean 4.19 rechecked 4,014 safe declarations across 182 project modules with [Replay.lean](../barrier/lean/Replay.lean). The base environment contains external dependencies only. The replay excluded 3,529 unsafe or partial compiler declarations. Those entries give no proof evidence. The complete transitive list of axioms in the safe project was `propext`, `Quot.sound` and `Classical.choice`. [Smoke.lean](../barrier/lean/Smoke.lean) checked 1,024 labels, six search or compatibility checks and twelve list comparisons. All 38 changes in [reject_changes.py](../barrier/lean/reject_changes.py) were rejected for their intended reasons. For instance, changing the exponent nine to eight in the update count or the margin one to two in the simultaneous comparison broke the corresponding consumer. This detects drift between stated and imported theorems. It does not establish the falsity of every altered inequality.

The first combined replay found a repeated generated equation for a supplementary charge. Importing the module that had already generated it removed the duplicate. The replay still rejects duplicate declarations. The published run includes that repair and the later depth results.

Run from [barrier/lean](../barrier/lean/) with the pinned toolchain and dependencies. The optional cache download can be replaced by a local mathlib build.

```bash
lake build Barrier Direct Profile
for file in *Acceptance.lean
do
  lake env lean -DwarningAsError=true "$file" || exit 1
done
lake env lean -DwarningAsError=true --run Replay.lean all
lake env lean -DwarningAsError=true --run Smoke.lean
python3 -BO reject_changes.py
```

## Reproducing the calculations

In this directory use Python 3.10 or newer. Only the standard library is needed. The scripts compare recomputed values with the adjacent JSON, including in optimized mode.

```bash
for file in code/*.py
do
  python3 -BO "$file" || exit 1
done
python3 -B package_preprint.py
```

| Check | Inputs and failure cases |
| --- | --- |
| [overlap](code/overlap.py) | Count the union of impure rules. Compare overlapping graphs with disjoint parts and check both choices of selector polarity. |
| [completion](code/completion.py) | 43,008 completion games, with 28,744 failures of the version omitting the anchor condition. |
| [primes](code/primes.py) | Hidden formulas, exact certificates, polarity and address examples. |
| [charge](code/charge.py) | Exhaust all Boolean functions through four bits. The first charging calculation checks 1,032,592 claims, with 49,152 failures when the exterior bonus is removed. |
| [prices](code/prices.py) | Exact rational rates, 4,508 substitution comparisons, 1,024 coefficient checks and 15,506 prime checks. Include examples requiring additional charges. |
| [weighted](code/weighted.py) | 2,080 listing tests, 9,178 returned primes and 2,520 discarded patterns. A nested example has 512 primes, seven through width four. Omitting the merge loses the all-one prime of four-bit AND. Sorting also handles 93,312 updates to 46,656 distinct keys that collide on ordinary 64-bit CPython. |
| [depth](code/depth.py) | 65,814 truth tables through four bits, 131,608 nonconstant sign cases, 634 univariate interval comparisons, and five ratios of pin weights. Enumerate every input of the complete height-three selector. Test 1,660 explicit searches, including repeated variables, early leaves and different pin orders. |
| [sketch](code/sketch.py) | Check projection identities for 67 subspaces, a small tensor code, center witnesses and a compression example where forgetting agreement on the sampled parity coordinates breaks the implication. |
| [scales](code/scales.py) | 21,952 carry cases and integer comparisons at very large parameter scales. These tests illustrate finite slack. They do not prove an asymptotic limit. |

The sorting implementation uses lists for the exponentially many updates and final answers. Local dictionaries have only polynomially many keys. A global Python hash table would not give the claimed worst-case time bound. Consecutive batches are processed in increasing width so all contributions arrive before a threshold is applied. For the explicit-tree search, duplicate outputs from different paths are removed by sorting.

For each observed univariate profile in the depth census the script splits the positive axis at the switch points in the recurrence. A fractional linear substitution maps a nonnegative variable to each interval. After clearing the positive denominator, nonnegative coefficients certify the comparison. The same test at five fixed ratios checks additional sections of the two-parameter statement. The all-real proof is independent of these experiments.

## Review and contributions

The development used bounded fresh-context AI reviews. They included independent proof reconstruction for overlapping output, cost and rank checks, and separate enumerations for the listing and extremal results. Findings changed the polarity of the supplied formula, made the enforceable clock explicit, and led to testing the simultaneous $7/8$ quantifier separately. A review of the earlier price bound proposed the exterior decomposition used to improve the additive constant. A later review found the colliding hash family. Another reader produced the duplicate path example and a separate count of the 128 inputs. The lead inspected the original source for the explanation comparison. These are internal checks. No external peer review or acceptance by the cited authors is claimed.

Nazeeh Abdul-Hadi selected the question, fixed the uniform, adaptive and weakly proper requirements, directed the continuation from the existing work, and requested independent source and proof checks, Lean verification and publication. Codex developed the extensions in this release, wrote and checked the proofs and programs, and prepared the manuscript and release files. The paper cites the prior conditional resolution and the earlier ingredients used here. The searches do not establish priority for every refinement.

The one-file archive contains `normal.tex` and its bibliography. The build script checks the archive member against the source and runs pdfLaTeX three times in each of two clean directories with shell escape disabled. It requires identical PDFs. The release uses TeX Live 2026. No arXiv submission is made by this script.
