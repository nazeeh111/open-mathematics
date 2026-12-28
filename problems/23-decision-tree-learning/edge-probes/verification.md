# What has been checked

[Question and answer](../README.md) · [Sources and priority](literature.md) · [Edge probes](probes.pdf) · [One missing answer](erasure.pdf) · [Run the examples](code/)

## Start with the claim

**The general problem has a conditional negative answer.** Molei Wang's [Theorem 1.1 and Appendix B](https://github.com/Lixiaoyiao/learning-theory-lean/blob/cb1a551860214020d9894b7d89ecf31aeef668ca/papers/09_cost_of_returning_decision_tree.pdf) already give it. The [prior-work audit](../prior/) covers that proof. The [new proof](probes.pdf#page=3) also controls how much of the graph each label reads. None of these results proves the randomized grid-clique hypothesis.

In an $h$ by $h$ grid, choose one vertex in each row. The question is whether every two choices can be joined by an edge of the given graph. Different rows may use the same column. The hypothesis excludes an algorithm running in $2^{o(h\log h)}$ time that accepts a graph with a solution with probability at least $2/3$ and always rejects graphs without one. A polynomial-time learner for [Open Problem 1](https://proceedings.mlr.press/v178/open-problem-blanc22a.html) would give such an algorithm in $2^{O(h)}$ time.

### How the reduction meets the learning requirements

| Requirement | Where it is used |
| --- | --- |
| At most $s$ leaves in some exact tree | Set $n=s=2^D$. When a clique exists, the construction gives depth at most $D$ for every draw, hence at most $s$ leaves. The learner gets only the numerical bound. |
| Adaptive membership queries | Fix the template and graph once. Evaluate each requested input with that same function. The bound $q$ applies to graph edges read for a **single reply**. No restriction on the next question depends on how earlier questions were chosen. |
| Uniform error | All $n$ bits are fair and independent, including the sign and unused padding. The target is balanced. The choice $\varepsilon=1/n$ suffices since the recovery threshold is $2^{-w}$ with $w=o(D)$. A learner for every tolerance must handle this choice. |
| Weak properness | The learner writes an ordinary tree. A polynomial clock on these parameters bounds its leaf count by $2^{CD}$ for some constant $C$. Choose constant $q$ with $(1-\delta)(q+1)>C$ for fixed $\delta$ in the theorem. No guarantee of at most $s$ output leaves is used. |
| Success probability | In the randomized construction the same good draw works for all graphs and all eligible trees. Two independent learner runs on this draw give at least $(1-o(1))8/9$ success, eventually above $2/3$. The deterministic construction removes the random draw. |
| Inputs outside the promise | Enforce the clock and discard malformed, timed-out or oversized returns. Check any proposed clique on the original graph. The proof needs no learning guarantee on a graph without a solution. Finitely many small dimensions can be handled by enumeration. |

The [greedy splitting example](../direct/mixed-depth.md) was checked separately against the [published theorem](https://proceedings.mlr.press/v306/soltani-moakhar26a.html). A low mean depth before conditioning need not survive a rare branch. That example concerns a particular algorithm. The barrier for arbitrary learners uses the computational hypothesis above.

## Three different kinds of evidence

1. The papers give the proofs for all sufficiently large instances, including the construction and its bit costs.
2. Lean checks finite statements. The grid specialization below uses the repository's earlier predicate construction. The new papers have separate formal results. The table spells out where a lemma still needs data or inequalities from the paper.
3. The Python checks use exact finite examples and deliberate errors. They cannot establish a statement about all sufficiently large dimensions.

### A finite implication in the original model

[GridAcceptance.lean](../barrier/lean/GridAcceptance.lean) is the shortest entry point. For every exponent $r$, and all sufficiently large $h$, the theorem supplies $n>0$ with $\lfloor\log_2 n\rfloor\le C h$ for a fixed explicit constant $C$. The number of queries and the number of output leaves are each capped at $n^r$. The learner has a finite tape of fair bits. At each node it can choose a different continuation for each answer. Failure to return a usable tree need not satisfy the accuracy requirement.

* [Block encoding](../barrier/lean/Direct/ProbeBlock.lean) gives each row $\lfloor\log_2 h\rfloor+1$ bits. It proves that satisfying all the resulting predicates is equivalent to a clique. Only increasing row pairs impose conditions. The extra binary strings can denote already used columns.
* [Assembly](../barrier/lean/Direct/ProbeGrid.lean) specializes [the finite predicate theorem](../barrier/lean/Direct/PairEnd.lean) to those tests. It gives a code with a decoder, the size estimates, a sample space and one exceptional set **before** the graph. It then gives admissible placements of the tests for every graph. The guarantee uses the actual oracle and list reader from [the construction](../barrier/lean/Direct/PairProtocol.lean). It holds for all admissible decoders and placements.
* [Interaction](../barrier/lean/Direct/Dialogue.lean) fixes one function for a run. The [search](../barrier/lean/Direct/ProbeTransfer.lean) uses two independent learner tapes and a shared draw. The list for a returned tree has length at most $n$ times its leaf count. Outside at most $1/8$ of the draws, every eligible accurate tree on a graph with a solution gives a list containing a solution. Every reported answer is sound, on every graph and every tape.
* If the learner succeeds on at least $2/3$ of its tapes for every balanced target with an exact tree within the promise, the resulting search succeeds on at least $(7/8)(1-1/9)=7/9$ of its tapes on every graph with a solution. The independent statement counts disagreement on the whole Boolean cube. In particular it never assumes that the learner can label examples from an auxiliary distribution.

Read the two statements together. The shorter statement `CheckGrid.accepted` records the operational guarantee. Taken alone, its existential choice of a list generator after seeing the graph could encode a previously known clique. The stronger [assembly theorem](../barrier/lean/Direct/ProbeGrid.lean) enforces the actual oracle and trial list for **every** admissible decoder and layout. The additional statement `CheckGrid.certified` checks exactly this binding against the assembly theorem.

The assembly theorem has no supplied graph-code existence hypothesis. It verifies a finite implication with quantifiers over strategies and sets of tapes. The proof uses mathematical choice. It does not verify an implementation of a Turing machine, uniform time for constructing the data, or a complexity separation. The reduction's running time requires the paper argument. This older construction has no new per-answer $q$-probe claim.

### New bounds and their scope

The independent statements are [ProbeAcceptance.lean](../barrier/lean/ProbeAcceptance.lean) and [ErasureAcceptance.lean](../barrier/lean/ErasureAcceptance.lean). Each restates what the imported proofs must supply.

| Result | Scope of the Lean proof |
| --- | --- |
| [Exact depth and size](../barrier/lean/Direct/ProbeSharp.lean) | For the signed absence rule, the condition and the set of inspected edges must both be independent of the sign bit. Given the depth and leaf bounds on graphs with a clique, the simultaneous upper bounds are $1+(q+1)(D-1)$ and $2\lfloor s/2\rfloor^{q+1}$ when $q<h$. Repeated tests are permitted. [Arbitrary adaptive readers](../barrier/lean/Direct/ProbeCap.lean) admit the majority bound with $2q+1$ disjoint columns. |
| [The $h^2$ threshold](../barrier/lean/Direct/ProbeThreshold.lean) | The proof uses cancellation on subcubes of graph inputs below the threshold. At the threshold, for $h\ge 2$, it constructs functions with depth one on graphs with a solution and unbounded exact depth on the empty graph. |
| [Approximation by planting a clique](../barrier/lean/Direct/ProbePlant.lean) | One insertion gives uniform error at most $q/h^2$ for arbitrary adaptive edge readers. The repeated version gives $\binom rk(q/h^2)^k$ for $k=\lceil r/2\rceil$. The oriented rule with a sign bit that always flips the label allows error at most $(q/h^2)^r$ after $r$ insertions. Samples may be repeated to represent rational weights. |
| [One missing value](../barrier/lean/Direct/ProbeAdversary.lean) | The task is exact deterministic recovery with an unknown support of size at most $q<N$. A strategy can query any nonempty set. The adversary leaves two consistent functions through $2q$ queries. [Pair comparisons](../barrier/lean/Direct/ProbePlayback.lean) prove the matching upper bound for $q<N$, where $N$ is the number of coordinates. For $q=N-1$ fixed query sets must contain every singleton and pair. |
| [Other graphs](../barrier/lean/Direct/ProbeInsertion.lean) | The comparison procedure substitutes ordinary trees. For a rule with graph probes fixed by the input, the proof gives error at most $(q/h^2)^r$ with depth $(2r-1)D$ and at most $s^{2r-1}$ leaves on a finite sample space. A family of insertions avoiding each allowed support at least once gives exact computation. |
| [Recovering a list](../barrier/lean/Direct/ProbeDecode.lean) | From a system of masks, the [sieve](../barrier/lean/Direct/ProbeSieve.lean) and [rounding argument](../barrier/lean/Direct/ProbeRound.lean) give at most $q$ assignments. [Simultaneous placement](../barrier/lean/Direct/ProbeSlots.lean) and the single joint test allow a missing edge per candidate. The statements require the indicated slot, distance, local prediction and budget conditions. |
| [From a tree to a clique](../barrier/lean/Direct/ProbeExtract.lean) | Under the stated inequalities at least $13/16$ of inputs visit paths testing at most $K$ distinct coordinates and have a list containing a clique. A path may repeat a test. The list can depend on both the tested set and the whole input. Recovery from just the transcript requires a further argument. `Valid` includes the placement and local prediction requirements. `Expansion` lower-bounds the number of distinct symbols on separated tables. [`Editable`](../barrier/lean/Direct/ProbeMass.lean) requires a common small set of coordinates on which typical inputs can be changed to flip the label while preserving the path. These are premises of this component. |
| [Exact computation on a yes graph](../barrier/lean/Direct/ProbeGuide.lean) | The proof builds the tree from the stated comparison, pointer, marker, coverage and final test conditions. [Shared comparisons](../barrier/lean/Direct/ProbeBank.lean) and [ordered elimination](../barrier/lean/Direct/ProbeOrder.lean) verify particular ingredients. They do not certify the whole parameter choice or the full parity extension. |
| [Deterministic list recovery](../barrier/lean/Direct/ProbeNetwork.lean) | [The pairing proof](../barrier/lean/Direct/ProbeMix.lean) counts multiplicities and tolerates incorrect intermediate records. [The count of distinct symbols](../barrier/lean/Direct/ProbePorts.lean) feeds into [the local checks](../barrier/lean/Direct/ProbeAux.lean). The same message must pass the named equalities, slot tests and edge tests. `Mixing` and `Loss` are explicit inequalities required of the graph and two local codes. Their constructions are in Section 11. |

For the last row, the paper gives a mixing error at most $\sigma\sqrt\beta$ when the right set has density $\beta$. At left density at least $1/32$, the edge density $e$ obeys $e\ge\beta/32-\sigma\sqrt\beta\ge\beta/40-40\sigma^2$. Thus $\beta\le40e+1600\sigma^2$. For fixed $u$ and $b=q+1$, the estimate $\sigma\sqrt b=o(1)$ eventually gives $1600\sigma^2 b\le 1/(1024u)$, as needed in the finite version. Parameters there use reciprocal integers for tolerances.

The new asymptotic lower bound, existence and efficient generation of the required codes and designs at those scales, the full parity and partition claims, the fixed-query asymptotics and the Fibonacci lower bound are proved in the papers. They are outside the formal claims above. There is no Lean theorem here asserting unconditional computational hardness.

## How to repeat the checks

From [barrier/lean](../barrier/lean/) use its pinned Lean 4.19.0 and mathlib versions. After preparing the dependencies, run

~~~sh
lake --no-cache build Direct.ProbeSharp Direct.ProbeOrder Direct.ProbeBank \
  Direct.ProbeExtract Direct.ProbeGuide Direct.ProbeThreshold Direct.ProbeNetwork \
  Direct.ProbeInsertion Direct.ProbeGrid
lake env python3 -BO check_probes.py
~~~

[The driver](../barrier/lean/check_probes.py) compiles each independent statement with warnings as errors. It checks altered copies in temporary namespaces and invokes [kernel replay](../barrier/lean/Replay.lean) with `probes`. The altered statements check that the consumers are sensitive to changes in the claims. A type mismatch does not in itself disprove the altered claim.

Lean’s kernel rechecked **2,468 safe declarations from 97 project modules**. The replay starts with external dependencies only. It reads the project modules as data, checks that all 67 named theorems are present after replay and audits every safe project declaration for transitive axioms. The complete list was `propext`, `Quot.sound` and `Classical.choice`. It excluded 2,491 unsafe or partial compiler declarations. These contribute no proof evidence. No problem-specific axioms or proof placeholders were accepted.

All 14 altered statements produced type mismatches.

* The six changes to the grid statements included substituting a solution chosen from the graph for the decoder’s actual trial list. That substitution fails the stronger `CheckGrid.certified` check even though the shorter operational statement alone would permit such a shortcut. Other changes affected the exceptional set, success probability, learner probability, output allowance and error.
* The five changes in the first paper concerned depth, graph access, pivot count, shared comparisons and the mass of successful inputs.
* The other three changed the companion paper’s upper or lower query bound or its approximation guarantee.

With no argument the original replay also passed on 607 safe declarations across 19 modules.

### Concrete examples and the source bundles

Run these commands from [this directory](./). The checks use Python 3.10 or later. The builds also require pdfLaTeX and the packages listed in the [build script](package_preprint.py).

~~~sh
python3 -BO code/independent.py
python3 -BO code/replay.py
python3 -BO code/erasure.py
python3 -B package_preprint.py
python3 -B package_preprint.py erasure
~~~

* The [independent reader](code/independent.py) uses only the saved example. It verifies eight adaptive queries, both ordinary trees, the uniform error $536870912/2^{43}=1/16384$ and a solution extracted from the returned tree. Six deliberate corruptions and an empty-graph test check rejection. The [full replay](code/) reconstructs the example and checks 72 parameter choices with integer bounds. This small example does not implement the asymptotic reduction.
* The [missing-entry tests](erasure.md) check all Boolean tables through four variables, the adversary's legal replies, the recursive depth witnesses through ten variables and a 120-leaf composed tree. They also try the reverse elimination rule.
* The two source archives each contain one `amsart` file with the bibliography included. The script builds each manuscript three times in each of two clean directories, using no shell escape, and requires byte-identical PDFs. The retained builds used TeX Live 2026. Use `--keep` followed by a fresh directory to keep the intermediate files. All 36 pages of [the main paper](probes.pdf) and all 10 pages of [the companion](erasure.pdf) were inspected as rendered pages. The final builds had no TeX warnings or overflowing lines. The link check covered 175 and 36 internal links respectively, with 16 and six cited references. All fonts were embedded.

## Credit and review

Nazeeh Abdul-Hadi chose the question, specified the uniform distribution, adaptive query model and weakly proper output, directed continuation from the existing work and requested independent checks, formal verification and publication. Codex developed the extensions in these two papers, wrote and checked the proofs, formalizations and programs, and prepared the manuscripts and repository materials. Molei Wang is credited for the prior conditional answer and for specific ingredients used in the new work. See [sources and priority](literature.md).

Fresh-context AI reviews covered the proof, deterministic construction, finite programs and missing-value paper. They prompted a citation for the affine transcript argument, explicit simultaneous checks on the stored records, a distinction between reversed pivots failing at zero and on some input, a more precise positive-error condition, and clarification of the distinction between the abstract search guarantee and the theorem binding the decoder to the construction. The results are unrefereed. The source bundles are prepared for submission. No arXiv submission is implied.
