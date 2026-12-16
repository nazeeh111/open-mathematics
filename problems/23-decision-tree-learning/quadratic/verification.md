# Verification and scope of the width threshold

[Paper](quadratic.pdf) · [LaTeX](quadratic.tex) · [Single-file archive](quadratic.tar.gz) · [Code and results](code/) · [Direct SAT proof](../direct/verification.md) · [First depth proof](../log-depth/verification.md) · [Model and prior work](../direct/literature.md)

## The original problem

[Blanc, Lange, Qiao and Tan, Open Problem 1](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf) ask for an ordinary decision tree under uniform error using membership queries. Page 2 permits an arbitrary output size under weak properness. We require probability at least $2/3$ and count the time required to write the tree.

**Theorem 1.3 is the implication for that model.** If the requested polynomial-time learner exists, every satisfiable $m$-variable 3-CNF $F$ has a randomized search procedure in $2^{O(m/\log m)}\operatorname{poly}(|F|)$ time, with failure probability at most $2/9$. All reported assignments satisfy the original input. This implication is unconditional. The exclusion of the learner rests on [Li’s Hypothesis 2.14](https://hexagonmath.org/pdf/2610.00613v2#page=11) at $C=3/4$ on CNFs with length counted in literal occurrences. There is no reliance on a Label Cover conjecture or on classical ETH.

The [published greedy bound](../direct/mixed-depth.md) was checked separately, before extending the reduction. None of the hardness proofs assumes that the arbitrary learner uses that splitting rule.

## A proof check against the quantifiers

* **Uniform error and adaptive queries.** A single draw fixes the coordinate layout, pointer convention, tests and expansions of the public target before the first query. The simulator uses no hidden satisfying assignment. The cover only proves existence of the small tree. Uniformity is required for error, and an adaptive query may be any bit string.
* **Realizability.** On every satisfiable instance and every draw the exact depth is at most $k+o(k)$ for a suitable ordinary tree. Taking $n=2^{2k+1}$ gives at most $n$ leaves. One can set $s=n$, $\varepsilon=1/n$. Larger output trees are allowed. An ordinary tree yields a partition with at most one nonempty graph per leaf. Every polynomial number of leaves fits the extraction limit after choosing the constant mask allowance for that polynomial.
* **Fixed sampler.** The good event in the [direct proof](../direct/direct-sat.pdf) controls all eligible colorings, masks and lists simultaneously. The modified cover instance retains only tests using a smaller mask allowance $u\le u_*$. Heavy blocks still occupy at most $1/2048$ of the blocks. The contradiction in the decoder uses the exact masks selected on light blocks, so its witness is retained. The sampler still uses $u_*$. This distinction matters for bounded $u$.
* **Worst-case depth.** The early stage reads just the proposed bucket and its name for each distinct candidate. It removes candidates with too many known rivals. A rival counts even if it would fail a different check. At most $2t+1$ survive per batch. The final stage leaves at most one. The full early check is required on that survivor. In the chosen integer scales $Pp/k=O(H^{-1/8}+p/k)$, $J(2t+1)q/k=O(u/p+u/H^{1/4})$ and $W/q=O(\sqrt{r}\,H^{-1/8})$ all tend to zero.
* **Nonlinear predictions.** Forcing a missed element inside a shallow zero graph costs at most $(9/8+o(1))q$ free bits. Different graphs may use different assignments. Their forced subsets are disjoint. On the entire uniform cube the exceptional mass is at most $2^{-(5/4-o(1))q}$. It is subtracted once. The proof never assumes that this exceptional fraction persists inside a graph. The balancing rule preserves each success whatever the branch bit does.
* **Confidence.** With probability at least $7/8$ every sufficiently small cover decodes. On each such draw two independent calls give at least one accurate output with probability at least $8/9$. Their product is $7/9$. Scanning the declared coordinates needs no search over nonlinear pivot functions. Off-promise runs are clocked, and every purported assignment is checked. An empty incidence rejects before any learner call. For an empty universe the decoder is tried directly.
* **Limits of the result.** The positive algorithm is a learner for the specified width class. No unrestricted polynomial-time algorithm is claimed. Theorem 1.5 is an unconditional representation lower bound without the promise of a small target tree. Its hypotheses differ from those of the conditional learning lower bound. Proposition 2.4 bounds the number of queries even at fixed error. This bound is compatible with polynomial time when $w\le\log n$. For the targets used in the SAT argument one public bit already has vanishing error.

## Formal checks in Lean 4

The [shared project](../barrier/lean/) pins Lean and mathlib 4.19.0. These finite results use ordinary Boolean inputs and explicit binary trees. The independent acceptance files state the conclusions separately and are never imported by a proof module.

### Exact adaptive learning

[LearnAcceptance.lean](../barrier/lean/LearnAcceptance.lean) asks for a family of programs indexed by a fair random table **before** the hidden target or its DNF representation is quantified. Each [program](../barrier/lean/Direct/Access.lean) can stop with an ordinary tree or ask a full Boolean input and continue as a function of the one-bit reply. The width-$w$ theorem permits every finite family of pairwise incompatible terms with at most $w$ coordinates in each, including zero terms. It returns a tree of depth at most $w^2$ with at most $2^{w^2}$ leaves on every tape. For each fixed admissible target, at least three quarters of the tapes give equality on the **entire** cube.

Writing $L=2^w(2n+nw+2)$, the input table has $nL$ fair bits. A proved upper bound on the maximum number of queries in a program, over all answer sequences, is

$$
(2^w\cdot n\cdot 2L+1)\,2^{(w+1)w}.
$$

The bound allows repeated queries. In [BinaryDifference](../barrier/lean/Direct/BinaryDifference.lean) the degree condition is phrased via iterated binary differences. The proof derives it directly for unambiguous formulas in [OracleDNF](../barrier/lean/Direct/OracleDNF.lean). [OracleSample](../barrier/lean/Direct/OracleSample.lean) counts all possible derivative tests on all restrictions before the adaptive choices. [OracleGrow](../barrier/lean/Direct/OracleGrow.lean) finds a support that can change the output at every point. [OracleTree](../barrier/lean/Direct/OracleTree.lean) compiles both branches. [OracleCorrect](../barrier/lean/Direct/OracleCorrect.lean) bounds disjoint sensitive blocks on just one side and counts exact tapes. [GrowAccess](../barrier/lean/Direct/GrowAccess.lean) and [LearnAccess](../barrier/lean/Direct/LearnAccess.lean) implement these operations in the query model and count the full construction, including the queries needed to build both subtrees.

### A single nonadaptive table

[ExactAcceptance.lean](../barrier/lean/ExactAcceptance.lean) fixes one table and one decoder before all hidden targets. With $\ell=\lfloor\log_2(2n+1)\rfloor+1$ and $B=(1+w\ell)2^w$, the table has $2^w(2B+1)$ entries. Every admissible formula is recovered exactly as a tree of depth at most $w(w+1)/2$. [Triangular](../barrier/lean/Direct/Triangular.lean) proves the depth bound by removing queried literals from surviving terms. [FormulaCode](../barrier/lean/Direct/FormulaCode.lean) proves the bound on the number of different functions, and [Universal](../barrier/lean/Direct/Universal.lean) proves the simultaneous separation and decoding claim.

This is Proposition 2.5. The decoder there can use arbitrary computation. The efficient method in Theorem 2.3 reconstructs a sparse Walsh expansion and compiles a binary polynomial. Its implementation and bit complexity are separate from the existential table proof. The adaptive proof similarly gives a query bound, with bit costs justified in the paper. The earlier [formal SAT search](../direct/verification.md) uses a different oracle and a different success count. The cyclic construction, graph error estimates and simulation cost in the present paper are mathematical proofs.

### Replay

From this directory, with the pinned 4.19.0 toolchain and mathlib, run the following. The optional mathlib cache can accelerate the build.

~~~sh
cd ../barrier/lean
lake build Barrier Direct Profile
for f in Acceptance DirectAcceptance AdaptiveAcceptance LengthAcceptance GateAcceptance LearnAcceptance ExactAcceptance ProfileAcceptance
do
  lake env lean -DwarningAsError=true "$f.lean" || exit 1
done
lake env lean -DwarningAsError=true --run Replay.lean all
lake env lean -DwarningAsError=true --run Smoke.lean
python3 -BO reject_changes.py
~~~

The [replay](../barrier/lean/Replay.lean) reads project modules as data, imports their external dependencies, rejects local safe axioms, rechecks the safe declarations with Lean’s kernel and collects their transitive axiom dependencies. The only transitive axioms found were <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>. The proofs use no <code>sorry</code>, admitted lemma, custom axiom or <code>native_decide</code>. The replay excludes unsafe or partial compiler helpers. It trusts Lean’s kernel, the external definitions and the stated mathematical translation.

The [first run with the adaptive program](https://github.com/nazeeh111/open-mathematics/actions/runs/49750981020/job/153262062805) and a separate local source build both replayed 1,997 safe declarations in 80 project modules. They also checked the 1,024 original smoke labels, six search or compatibility cases and 12 list comparisons. The [negative controls](../barrier/lean/reject_changes.py) use transient files to alter the success counts, budget, height, and transitive axiom check. Rejecting a change tests that the existing proof cannot simply be reused at the altered statement. It does not establish that every constant in a theorem is optimal.

The [clean Linux build and replay](https://github.com/nazeeh111/open-mathematics/actions/runs/49764368932/job/153306976366) on 16 December 2026 used [proof commit c9daeb4d](https://github.com/nazeeh111/open-mathematics/tree/c9daeb4dc1ea2bf1874dd5bb25d7582cbb2f4e60/problems/23-decision-tree-learning/barrier/lean) and [this workflow](https://github.com/nazeeh111/open-mathematics/blob/c9daeb4dc1ea2bf1874dd5bb25d7582cbb2f4e60/.github/workflows/verify-23.yml). It checked both new acceptance files alongside the earlier ones, replayed 2,043 safe declarations in 83 project modules, and found only `propext`, `Classical.choice` and `Quot.sound` in their transitive axiom dependencies. The executable cross-check verified 1,024 labels, six search or compatibility checks and 12 list comparisons. All 13 negative controls failed in the expected way, including the attempted replacement of $w(w+1)$ by $w^2$ in the doubled height bound. The Lean sources and four sets of program files below entry 23 were compared with the verification commit before publication.

## Reproducible finite evidence

Use [the three commands](README.md#reproduction) without the optional regeneration flag. They recompute the records under optimized Python and compare canonical JSON byte for byte. The programs include negative controls. No simulation is used as a substitute for the asymptotic proof.

| Check | What was tested |
| --- | --- |
| [Adaptive learner](code/test_learning.py) | 790 runs on 786 distinct functions, including every truth table through three variables. All 10,314 point comparisons passed. In 385 cases the two one-sided block sensitivities differ. A second target hides seven active variables among 73. The run used 2,936 samples and 5,684,124 distinct labels, returning 28 leaves and depth five. The tree reads only the active variables and is correct on all 128 assignments. |
| [Adaptive controls](code/learning.json) | A deliberately blind all-zero tape fails on the three-bit AND. A linear monomial can be inclusion-maximal while another has degree three. The one-query shortcut is checked only for a bound forcing constancy. |
| [Deterministic learner](code/test_nonadaptive.py) | Every truth table through three bits with its minimum unambiguous width determined by an independent exact cover calculation. All 2,122 input checks passed. The test also checks 384 field projections, including bad hashes, and 448 color maps on 73 variables. The same list of 1,876 queries suffices on three parity examples with known sparsity one and at most two relevant variables. |
| [Address functions](code/nonadaptive.json) | The 64 distinct balanced two-level address functions on nine variables have minimum pairwise Hamming distance 128 on the 512 inputs. The paper’s correlation argument also handles larger tolerances. |
| [Cyclic comparisons](code/cyclic.py) | All 65,536 four-bucket words, 13,500 positive inputs and no double winner. Removing equality at a tied minimum produces 1,411 collisions. An additional 81,920 capped tests use a smaller density threshold parameter to exercise short examples. |
| [Pruning](code/audit.py) | At eight buckets, 743,932 cross-bucket pairs and 58,800 strict subset-prefix comparisons. One explicit directed cycle attains three survivors at $t=1$. Among 3,500 seeded partial lists, 487 retained candidates failed a full check. The full early test cannot be dropped. |
| [Read cap and names](code/audit.json) | At $q=1024$ the rival checks accepted 1,023,999 and 1,024,000 distinct reads. The next case needed 1,024,001 and was rejected before reading the extra bit. A length-32 name code with minimum distance eight recovered every one of 33,856 corruptions through radius two. A separate test at $q=4096$ left at least 3,905 high starts in 64 examples with three zeros. |
| [Balance](code/levels.py) | An 81-bit instance with raw guarded probability $2313/67108864$. All 171 disjoint terms have width at most 31, with total mass exactly $1/2$. The public evaluator, cover procedure and DNF agree on 1,215 inputs including all threshold boundaries. |
| [Two levels](code/levels.py) | A scaled 297-bit instance uses three early batches and one final batch. The public evaluator and cover procedure agree on 3,510 calls, with 288 joint forcing choices. A crowded input keeps five early proposals and one final winner. A previously unseen rival changes the result. The largest observed cost was 167 queries against a bound of 352. |
| [Dependence and scales](code/audit.py) | 544 graph cells including 496 with nonlinear dependence, plus a case losing every forced point inside one graph. Fourteen compressed arithmetic examples check integer inequalities on illustrative polynomial envelopes. The small gate fixtures use literal names and reduced parameters. They do not construct a full asymptotic SAT instance. |

## Literature, review and contributions

The [original source record](../direct/literature.md) covers the research branches, uniform model, recent greedy result, SAT rate and limits of the public search. The mixed-depth claim was checked against the [published ICML version](https://proceedings.mlr.press/v306/soltani-moakhar26a.html). The SAT contradiction specifically needs the quantitative length hypothesis. Qualitative subexponential algorithms alone do not settle that rate.

The maximum-monomial argument appears in [Midrijānis, Lemma 3](https://arxiv.org/pdf/quant-ph/0403168v2#page=3). The [public asymmetric formalization](https://mathematics.distributed.systems/proofs/open-boolean-sensitivity-decision-trees/SensitivityDecisionTrees.lean) states the binary block-sensitivity depth bound. The exact Walsh recovery guarantee follows from [Cheraghchi and Indyk, Theorem 1](https://arxiv.org/pdf/1504.07648#page=4) together with [Abasi, Bshouty and Mazzawi, Lemma 4](https://arxiv.org/pdf/1502.04137#page=7). [Bshouty and Costa, Lemma 7](https://arxiv.org/pdf/1706.06934#page=11) also record the projection method. [Bshouty and Haddad, Appendix F.2](https://arxiv.org/pdf/2604.05615v2#page=36) discuss randomized recovery. The paper supplies a direct deterministic proof and turns the expansion into a tree. [Pabbaraju’s signed sets](https://arxiv.org/pdf/2608.02533v2#page=13) underlie the rival tests. The earlier quadratic certificate separation concerns the all-zero input. Here the mass of shallow graph parts and the uniform approximation error are controlled.

Separate fresh-context AI readings checked the two-level proposal, then the paper and its dependence on the earlier SAT decoder. Other reviews checked the hidden formula method and nonadaptive recovery. They identified the need for a universal quantifier over hypothetical half-sets in the zero-certificate proof, the precise range of the time exclusions, the nonnegative rival limit, credit for the transform and projection results, and the zero-bound condition for immediate termination. A proposed single-level graph construction used too many primary comparisons for the present tolerance. The early screening stage and smaller clusters remove that loss. The reviews also tested the pair counts, prefix estimates and the independently recomputed query counts. These were internal checks without external peer review.

Nazeeh Abdul-Hadi set the question, required the exact uniform, adaptive and weakly proper model, and directed the independent recheck, mathematical investigation, formal verification and release. Codex developed the extensions, wrote the paper, formalized the finite statements, and prepared the executable checks and archive. A fresh reviewer pointed out the smaller cover allowance and the deterministic application to binary degree times one-sided block sensitivity. This record distinguishes those roles from the cited authors’ results. The article has not been submitted to arXiv.
