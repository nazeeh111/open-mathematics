# 23 · Proper learning of decision trees

**[Monotone targets · Four switches in a sealed box](gate-rank/hidden-scan/)**

[![Asking whether the machine runs over its limit gives one yes for A, three for B, none for C and two for D. The hidden order is C, A, D, B.](gate-rank/hidden-scan/order.svg)](https://nazeeh111.github.io/research/decision-tree-learning/hidden-scan/)

[Try all 24 orders](https://nazeeh111.github.io/research/decision-tree-learning/hidden-scan/) · [27-page paper](gate-rank/frequency.pdf) · [LaTeX](gate-rank/frequency.tex) · [Source bundle](gate-rank/frequency.tar.gz) · [Run the learners](gate-rank/code/README.md#learning-an-interrupted-scan) · [Formal checks](gate-rank/lean/README.md#learning-an-interrupted-scan)

**Why learn an order?** A decision tree may switch at every node between questions that often change the answer and questions that occur in many polynomial terms. On the [constructed increasing targets](gate-rank/frequency.pdf#page=3), even a weighted combination of those scores can require more than polynomially many leaves. A different algorithm uses the rare inputs that make a scan run over its limit. It learns an exact ordinary tree on the same family in polynomial time. The [main investigation](gate-rank/research.md) addresses all error levels. The unrestricted monotone question remains open.

**[The last eight mistakes · Fitting decision trees to high accuracy](precision/)**

[![Mistakes drop from 56 to eight to zero. All eight in the second pass occupy the outlined square.](precision/votes/mistakes.svg)](https://nazeeh111.github.io/research/decision-tree-learning/precision/)

The learner gets 248 of 256 ballots right. Every remaining mistake needs the same question. [Change a vote, compare four trees and follow the answers](https://nazeeh111.github.io/research/decision-tree-learning/precision/).

The [new time bound](precision/precision.pdf#page=3) applies to all Boolean targets with a small tree. At high accuracy it improves the exponent in Wang’s general bound. Given the additional promise that the target is increasing, the deterministic version makes at most $(n+1)s$ membership queries. A separate polynomial learner handles the increasing examples that force the first search to do too much work. The monotone question remains open without extra conditions.

[Illustrated paper](precision/precision.pdf) · [Source](precision/precision.tar.gz) · [Run the learners](precision/code/) · [Lean and checks](precision/verification.md)

**[Monotone targets · The ninth question](gate-rank/bounded/)**

[![The first path still needs d. The second path remembers b, so its ninth test suffices to turn on the light.](gate-rank/bounded/paths.png)](https://nazeeh111.github.io/research/decision-tree-learning/saved-question/)

[Try both paths](https://nazeeh111.github.io/research/decision-tree-learning/saved-question/) · [Illustrated guide](gate-rank/bounded/) · [32-page paper](gate-rank/bounded.pdf) · [Run the learner](gate-rank/code/README.md#bounded-occurrence-at-every-gate) · [Lean coverage](gate-rank/lean/README.md#bounded-occurrence-at-every-gate)

**Constructive partial result.** The [new theorem](gate-rank/bounded.pdf#page=2) removes the extra condition on the children in each row. Hidden rules can have any depth and any row length when each gate has bounded occurrences or enough symmetry. The learner sees only membership answers. It counts every copy of the tree it writes, even on rare branches. The unrestricted monotone question remains open.

**[Five voters · When does the fourth vote matter?](repetition/)**

[![D can change two of four remaining ballots. These two are only a sixth of all D’s deciding ballots.](repetition/votes/ballots.svg)](https://nazeeh111.github.io/research/decision-tree-learning/repetition/)

The learner sees every labeled ballot. With one cutoff it listens to A alone and makes ten mistakes. With a lower cutoff it writes a 20-leaf tree and gets every ballot right. [Try the four trees](https://nazeeh111.github.io/research/decision-tree-learning/repetition/) · [Paper](repetition/repeat.pdf) · [LaTeX](repetition/repeat.tex) · [Source bundle](repetition/repeat.tar.gz) · [Run the learners](repetition/code/) · [Lean 4 and checks](repetition/verification.md)

**Constructive partial result.** [Theorem 6.1](repetition/repeat.pdf#page=17) uses $O(s\log(2n+2)/\varepsilon)$ independent uniform examples of an increasing rule and returns at most $s$ leaves. The time is polynomial in the [range of repetition and accuracy in Corollary 1.2](repetition/repeat.pdf#page=3). Here we count copies of a variable in the whole tree. The next study counts occurrences inside individual gates. Both leave the general monotone problem open.

**[Monotone targets · Which group can the tree skip?](gate-rank/paired/)**

[![Four groups vote in a line. Ask B first. If B says no, skip A. If B says yes, skip D.](gate-rank/paired/groups.png)](gate-rank/paired/)

[Illustrated guide](gate-rank/paired/) · [Explore all 4,096 inputs](https://nazeeh111.github.io/research/decision-tree-learning/skipped-votes/) · [Paper](gate-rank/paired.pdf) · [Run the learner](gate-rank/code/README.md#accounting-for-failed-tests) · [Lean 4](gate-rank/lean/README.md#accounting-for-failed-tests)

**Constructive partial result.** With just 462 membership answers, the learner wrote the exact tree with 126 leaves. Allowing 128 mistakes among 4,096 inputs reduced it to 110 leaves. The general proof charges for failed tests and every copy of a subtree, even on rare branches.

[Theorem 1.1](gate-rank/paired.pdf#page=3) allows arbitrarily many levels when each gate meets the stated occurrence and row conditions or has enough symmetry. The [earlier six-switch example](gate-rank/guards/) explains why price alone can mislead. The full monotone question remains open. The conditional barrier below concerns unrestricted targets.

## Resolution of the conditional-barrier question

**The conditional barrier is known.** [Molei Wang, Theorem 1.1 and Appendix B](https://github.com/Lixiaoyiao/learning-theory-lean/blob/cb1a551860214020d9894b7d89ecf31aeef668ca/papers/09_cost_of_returning_decision_tree.pdf) proved it for [Blanc, Lange, Qiao and Tan’s Open Problem 1](https://proceedings.mlr.press/v178/open-problem-blanc22a.html). The learner gets adaptive membership queries and must return an explicit tree with uniform error at most $\varepsilon$ with probability at least $2/3$. It may write a tree larger than the promised $s$ leaves.

A polynomial learner would give a $2^{O(h)}$ one-sided randomized search for a clique containing one vertex from each row of an $h$ by $h$ grid. The randomized grid-clique hypothesis rules out this running time. There is no unconditional resolution in the sources checked. Wang’s fixed-error result uses a separate approximation hypothesis. [Prior proof and SAT consequence](prior/) · [Replay of Wang’s finite Lean proof](https://github.com/nazeeh111/open-mathematics/actions/runs/49798206356/job/153423161626) · [Source check](edge-probes/literature.md)

## Four bits to check, four and a half to find

[Interactive address table](https://nazeeh111.github.io/research/decision-tree-learning/#subcube-partitions) · [Illustrated guide](edge-probes/uniform.md) · [Paper](edge-probes/uniform.pdf) · [LaTeX](edge-probes/uniform.tex) · [arXiv bundle](edge-probes/uniform.tar.gz) · [Lean on certificates](barrier/lean/FairAcceptance.lean) · [Lean on the threshold](barrier/lean/ThresholdAcceptance.lean)

Two addresses can point to the same bit. Checking a proposed pair can be cheaper than discovering which pair to use. With $j$ levels of the table, every input has a certificate of $4^j$ bits, but the best exact tree reads $(9/2)^j$ bits on average. Even at uniform error one third, no fixed power of the number of cells bounds the required number of leaves. This gives the separation sought by [Köhler-Schindler and Steif](https://arxiv.org/abs/2408.12995) and resolves their three-bit example. Their general composition conjecture fails.

**How much of the graph can one label read?** Let $N=h^2$ be the number of possible edges between two rows. For adaptive choices, a polynomial size bound at fixed positive error below one half holds on every graph if the budget stays below half of $N$ by a fixed fraction and every graph with a solution has a small exact tree. At exactly half, [Theorem 8.1](edge-probes/uniform.pdf#page=20) gives examples with at most $2N$ leaves on all graphs with solutions and more than any fixed power of $N$ needed on the empty graph. [Lean statement](barrier/lean/ThresholdAcceptance.lean) · [Worked scans](edge-probes/code/half.py)

One edge between the first two rows already makes these examples easy. A computational barrier at fixed error under the same exact Grid Clique hypothesis would require more. The [paper on increasing functions](average-cost/) gives a six-bit example and a separate construction with a growing cost gap.

## How many graph edges does one answer read?

[Short guide](edge-probes/) · [Paper](edge-probes/probes.pdf) · [LaTeX](edge-probes/probes.tex) · [arXiv source](edge-probes/probes.tar.gz) · [Example](edge-probes/code/) · [Lean and verification scope](edge-probes/verification.md)

**With two probes, the exponent is three.** On a grid with at least three rows a label may flip a designated bit if a public condition holds and two specified edges are missing. If every graph with a solution has an exact tree of at most $s$ leaves, then every graph has one of at most $2\lfloor s/2\rfloor^3$ leaves for this rule. The condition and the edge locations depend only on the other input bits. The deterministic construction comes arbitrarily close to the exponent three even when approximation is allowed at the stated precision. In the proved range the general exponent is $q+1$ for $q$ probes.

This limits the cost of answering each query. The learner may still ask as many questions as its running time permits. The [eight-query example](edge-probes/code/) has a 124-leaf exact tree and a 65,100-leaf returned tree at uniform error exactly $1/16{,}384$.

### Recovering one missing answer

When at most $q$ of $N>q$ bits matter, **$2q+1$ queries are necessary and sufficient** to recover one missing truth-table entry from the others in the worst case. For example, three relevant bits among four take seven adaptive queries or ten questions fixed in advance. The [companion paper](edge-probes/erasure.pdf) uses this result to show why a fixed positive error allows small approximating trees on all graphs when each answer reads a fixed fraction below $h^2$ edges at locations selected before the first probe. [Try the example](edge-probes/erasure.md) · [LaTeX](edge-probes/erasure.tex) · [Archive](edge-probes/erasure.tar.gz)

## Monotone targets under uniform error

**Open for unrestricted increasing targets.** The [Section 4 investigation](gate-rank/) gives a deterministic [membership learner](gate-rank/code/adaptive.py) with explicit ordinary tree output. Every promised target has a polynomial output bound. The general search time here is quasipolynomial.

* [Learning with repeated variables](repetition/) keeps the original leaf budget. For fixed error, a growing bound $r=s^{O(1/\log\log s)}$ on copies of each question suffices for polynomial time. [Two tests on a vote](repetition/repeat.pdf#page=5) · [Using fewer examples](repetition/repeat.pdf#page=17) · [Exact recovery from comparisons](repetition/repeat.pdf#page=32) · [Why the searches can still be slow](repetition/repeat.pdf#page=23).
* [What can the search forget?](gate-rank/bounded/) Two paths can share the next calculation even when the tree has to ask different questions.
* [How much do failed tests cost?](gate-rank/paired/) Two different paths can each bound the same final strategy. [Theorem 9.1](gate-rank/paired.pdf#page=25) also permits expensive early questions. The guarantee depends on the size of the remaining search. [Try all voting patterns](https://nazeeh111.github.io/research/decision-tree-learning/skipped-votes/).
* [Which switch should you check first?](gate-rank/guards.pdf#page=8) [Compare all six starts](https://nazeeh111.github.io/research/decision-tree-learning/guards/). The [learner](gate-rank/code/README.md#nested-bounded-occurrence-gates) handles hidden groups that share large subtrees. The guarantee requires a private marked input for each group using marks, bounded local occurrence and a bounded number of unmarked steps per path. Gates with logarithmically many classes of interchangeable inputs are also allowed. [Paper](gate-rank/guards.pdf) · [LaTeX](gate-rank/guards.tex) · [Source bundle](gate-rank/guards.tar.gz) · [Lean 4](gate-rank/lean/README.md#nested-bounded-occurrence-gates) · [Evidence](gate-rank/verification.md)
* [Can two changes hide each other?](test-lists/) Protecting the signs of a fixed list of polynomials has cost polynomial in the list length for fixed degree. The [learner](test-lists/code/API.md) can group changing edges by the compulsory bits of each explanation. On eight switches it wrote a 66-leaf tree with all 256 answers correct. [Try both examples](https://nazeeh111.github.io/research/decision-tree-learning/test-lists/) · [Paper](test-lists/lists.pdf) · [LaTeX](test-lists/lists.tex) · [Source bundle](test-lists/lists.tar.gz) · [Proof scope and replay](test-lists/verification.md) · [Remaining obstruction](test-lists/lists.pdf#page=23)
* [When is the next question a waste?](gate-rank/transcripts.pdf) One zero rules out an entire row. The greedy rule keeps asking about it. [Try the repair](https://nazeeh111.github.io/research/decision-tree-learning/transcripts/). The [learner](gate-rank/code/README.md#learning-from-changing-edges) runs in polynomial time for a fixed number of bounded-degree hidden tests and logarithmically many extra bits. It also handles [bounded occurrences](gate-rank/transcripts.pdf#page=22) in minimal certificates. [LaTeX](gate-rank/transcripts.tex) · [Source bundle](gate-rank/transcripts.tar.gz) · [Lean scope](gate-rank/lean/README.md#learning-from-changing-edges) · [Checks](gate-rank/verification.md)
* [Which sensors can the tree skip?](prime-moves/) Varying the prices of two blocks and counting walks between minimal inputs gives an exact learner. Different settings may pass different tests. On the nine-bit device, 104 queries suffice to write a 49-leaf tree. [Trace all 512 inputs](https://nazeeh111.github.io/research/decision-tree-learning/moves/) · [Paper](prime-moves/moves.pdf) · [LaTeX](prime-moves/moves.tex) · [Bundle](prime-moves/moves.tar.gz) · [Verification](prime-moves/verification.md)
* [Which switch comes first?](gate-rank/markers.pdf) The top three scores point to data bits. The fourth choice starts a correct tree. [Try all 64 inputs](https://nazeeh111.github.io/research/decision-tree-learning/markers/). Comparing small rules gives a deterministic [exact learner](gate-rank/code/README.md#comparing-small-rules) for hidden groups with limited overlap. The [agreement bound](gate-rank/markers.pdf#page=3) concerns a restricted description of approximants. [LaTeX](gate-rank/markers.tex) · [Source bundle](gate-rank/markers.tar.gz) · [Verification](gate-rank/verification.md)
* [Ten leaves or eleven?](gate-rank/pivots.pdf#page=14) One switch adds two edges on a five-bit input. [Try all 120 orders](https://nazeeh111.github.io/research/decision-tree-learning/pivots/). The [exact learner](gate-rank/code/README.md#hidden-addresses-and-pivot-orders) looks for the small rules selected by a hidden address. It runs in polynomial time under a [cost bound](gate-rank/pivots.pdf#page=4), including on targets where choosing the pivot in any one fixed order requires more leaves than every quasipolynomial at constant error. [Paper](gate-rank/pivots.pdf) · [LaTeX](gate-rank/pivots.tex) · [Bundle](gate-rank/pivots.tar.gz) · [Proof coverage](gate-rank/lean/README.md#hidden-addresses-and-pivot-orders).
* [One board, two questions](gate-rank/orientations.pdf#page=2) shows how a hidden control can change which test to apply. The [learner](gate-rank/code/README.md#one-board-and-two-questions) finds the switch and writes an ordinary tree. The [classification](gate-rank/orientations.pdf#page=5) explains why the search works under the paired restriction condition. The [fixed-order lower bound](gate-rank/orientations.pdf#page=23) holds even at constant error. [What remains open](gate-rank/orientations.pdf#page=27) · [LaTeX](gate-rank/orientations.tex) · [Source bundle](gate-rank/orientations.tar.gz).
* [Learning nested matroid gates](gate-rank/matroid.pdf#page=2) covers cycle detection, thresholds and any nesting of matroid dependence tests or their Boolean duals on disjoint inputs. The [learner](gate-rank/code/matroid.py) gets only the usual membership queries and parameters. It constructs an ordinary tree in polynomial time and counts every copy. [Section 6](gate-rank/matroid.pdf#page=18) allows a fixed number of control lists per canonical gate even at unbounded height. [Run the example](gate-rank/code/README.md#learning-nested-matroid-gates) · [What still fails](gate-rank/matroid.pdf#page=23).
* [Six leaves or eight?](gate-rank/lookahead.pdf#page=2) Two-step lookahead chooses the larger tree on a four-bit example. On a family with exact depth at most $D$, even a fixed horizon $h=o(D)$ can force more leaves than any polynomial in $2^D$ at fixed error below one half. [Theorem 1.2](gate-rank/lookahead.pdf#page=4) lets the tree mix several rules. The [exact learner](gate-rank/code/selector_exact.py) handles that family in polynomial time with $s=2^D$. [Check the figures](gate-rank/code/README.md#checking-lookahead).
* [Changing groups](changing-groups/) gives a deterministic polynomial-time learner if logarithmically many controls select disjoint groups, each with bounded positive certificate size. The entire partition can change. [Light board](https://nazeeh111.github.io/research/decision-tree-learning/#changing-groups) · [Paper](changing-groups/groups.pdf) · [LaTeX](changing-groups/groups.tex) · [Bundle](changing-groups/groups.tar.gz) · [Proofs and checks](changing-groups/verification.md)
* [Finding a hidden address](hidden-address/) allows $k$ hidden switches to select a rule on at most $w$ other bits. Both parameters may grow. When comparable nonconstant sections agree, it learns an exact ordinary tree in $4^k 2^w \operatorname{poly}(n+1)$ time. [Try the repairs](https://nazeeh111.github.io/research/decision-tree-learning/repair/) · [Paper](hidden-address/address.pdf) · [LaTeX](hidden-address/address.tex) · [Bundle](hidden-address/address.tar.gz) · [Formal scope](hidden-address/verification.md)
* [A hidden variable order](hidden-order/) gives a deterministic polynomial-time learner if one unknown reading order uses only a fixed number of memory states. It finds an exact program with at most $(n+1)s$ membership queries, then writes an approximate ordinary tree. [Follow a path](https://nazeeh111.github.io/research/decision-tree-learning/order/) · [Paper](hidden-order/order.pdf) · [LaTeX](hidden-order/order.tex) · [Bundle](hidden-order/order.tar.gz) · [Formal scope](hidden-order/verification.md)
* [Twelve switches and eight lights](hidden-controls/) show how a learner can work even when all switches tie in influence. The [main theorem](hidden-controls/controls.pdf#page=3) allows overlapping hidden tests. A separate [membership learner](hidden-controls/controls.pdf#page=19) finds short certificates by randomly removing bits. [LaTeX](hidden-controls/controls.tex) · [Source bundle](hidden-controls/controls.tar.gz) · [Checks](hidden-controls/verification.md)
* [Can a partition cost less than a tree?](average-cost/) Yes. On six fair bits the exact averages are $33/8$ and $67/16$. This answers [Question 2.1 of Köhler-Schindler and Steif](https://research.chalmers.se/publication/551459/file/551459_Fulltext.pdf#page=11). [Theorem 1.2](average-cost/partitions.pdf#page=2) shows that the ratio can grow as a power of the dimension. [LaTeX](average-cost/partitions.tex) · [Source bundle](average-cost/partitions.tar.gz) · [Lean and checks](average-cost/verification.md)
* [Learning from estimates and partial labels](partial-trees/) gives a learner using only uniform examples for increasing targets of bounded rank, including after separated groups of tests. A separate [membership learner](partial-trees/pieces.pdf#page=4) handles hidden formulas. In [Figure 3](partial-trees/pieces.pdf#page=17), one of 64 words is still outside the recorded certificates. The returned tree answers all 64 correctly. [LaTeX](partial-trees/pieces.tex) · [Source bundle](partial-trees/pieces.tar.gz) · [Lean and program checks](partial-trees/verification.md)
* [Small groups of bits](gate-rank/#when-the-bits-fall-into-small-groups) gives an [exact tree](gate-rank/integrity.pdf#page=9) using at most $(n+1)s$ queries. A [second learner](gate-rank/interleaving.pdf#page=2) fixes its queries in advance and can ignore sufficiently rare pair interactions. Each takes polynomial total time when deleting a logarithmic number of bits leaves logarithmic-sized groups in either of two graphs, one for AND and one for OR. These conditions can fail for small trees. The [worked example](gate-rank/code/README.md#learning-from-groups-of-bits) counts every repeated test.
* The [graph step](gate-rank/integrity.pdf) answers the [MFCS 2024 approximation question](https://drops.dagstuhl.de/storage/00lipics/lipics-vol306-mfcs2024/LIPIcs.MFCS.2024.58/LIPIcs.MFCS.2024.58.pdf#page=12) about vertex integrity. At any fixed relative error, the deterministic algorithm takes time single-exponential in the optimum times a polynomial in the input length.
* [Exact learning of monotone selectors](gate-rank/selectors.pdf) returns an exact ordinary tree with at most $ns^2/2$ leaves for nonconstant targets. Its [learner](gate-rank/code/selector_exact.py) takes polynomial time if each canonical gate admits controls on $O(\log(2ns))$ raw bits that leave at most one other input relevant at a time. The gate structure is hidden. For three surviving inputs a [lower bound](gate-rank/selectors.pdf#page=19) forces accurate small trees to probe almost every candidate block on some paths. It applies even to a family the learner handles. [Source bundle](gate-rank/selectors.tar.gz) · [Worked example](gate-rank/code/README.md#exact-selectors) · [Scope of the Lean proofs](gate-rank/lean/README.md#exact-selectors-and-relevance)
* [Two comparison paths](continuations/) explains how an unknown rule can contain one arbitrarily large input at each level. The [paper](continuations/paths.pdf) gives the precise conditions on the switches and on multiple large inputs. After 14,885 queries to a 26-bit target, the [learner](continuations/code/learn.py) wrote a [5,092-leaf tree](continuations/code/tree.json) with zero error. See the [source bundle](continuations/paths.tar.gz) and [verification record](continuations/verification.md).
* [Charging data requests](two-data/) allows dense triples of data inputs at arbitrary nesting depth under a square-root bound on each child's minimum cherry count and a logarithmic bound on control cost. The [paper](two-data/simulations.pdf) gives a second rule for exceptional inputs and a sharper depth bound for pairs. The [learner](two-data/code/learner.py) produced 630 leaves and zero errors on an 18-bit selector. See the [source bundle](two-data/simulations.tar.gz) and [verification record](two-data/verification.md).
* [Weighted hitting sets](gate-rank/histories.pdf) allows arbitrary pairs of data inputs to survive under $O(\log(2ns))$ read-once controls per gate, with no height bound. More generally [Theorem 1.2](gate-rank/histories.pdf#page=3) treats bounded sections on a fixed number of levels with unrestricted nesting through marked inputs under a purity condition. The [learner](gate-rank/code/histories.py) used 39 leaves on an example where the first eligible control rule used 950. [Run the comparison](gate-rank/code/README.md#weighted-hitting-sets) · [LaTeX](gate-rank/histories.tex) · [Archive](gate-rank/histories.tar.gz)
* [Locating relevant gate inputs](gate-rank/sections.pdf) allows any two data positions to remain relevant after the controls at a gate are fixed. The pair can depend on their answers. With $O(\log(2ns))$ decision lists for the controls at each gate of a hidden disjoint formula, the [learner](gate-rank/code/sections.py) runs in polynomial time at arbitrary height. [Theorem 1.3](gate-rank/sections.pdf#page=4) also covers longer sections using a common connective and certain mixed functions. [Ten-bit example](gate-rank/code/README.md#locating-gate-inputs) · [LaTeX](gate-rank/sections.tex) · [Source bundle](gate-rank/sections.tar.gz)
* [Unequal input costs](priced-gates/) combines the rank of a subformula with the symmetries of the gate using its output. The [learner](priced-gates/code/learner.py) takes no formula or partition. It runs in polynomial time if, at every gate with $m$ classes of interchangeable slots, all but $O(\log(2ns))$ classes have price at least $\delta\log_2 m$ for a fixed $\delta>0$. The [general bound](priced-gates/search.pdf#page=3) counts affordable subsets. The [example](priced-gates/example.py) exports two ordinary decision trees.
* [Signed subcubes and hidden choices](three-inputs/) extends the marked-input learner from one to three simultaneously relevant positions. A separate learner handles Boolean combinations of boundedly many increasing DNFs of fixed width. Both write an ordinary tree and use no formula or subcube list as input.
* [Searching subsets of gate inputs](gate-rank/subsets.pdf) permits gates of unbounded arity in hidden disjoint formulas of arbitrary height. One sufficient condition allows $O(\log(2ns))$ decision lists per gate to select at most one further input from arbitrarily many data inputs. The [learner](gate-rank/code/slot_search.py) needs no partition and can combine this rule with a separate bound using minimal certificates. [Example and replay](gate-rank/code/README.md#searching-gate-inputs) · [LaTeX](gate-rank/subsets.tex) · [Archive](gate-rank/subsets.tar.gz)
* [Hidden symmetries and restrictions](gate-rank/symmetries.pdf) gives a deterministic [exact learner](gate-rank/code/count_classes.py) using the possible counts in groups of interchangeable bits. It runs in polynomial time for any increasing function of $N$ disjoint majorities on at least $\eta\log(2N)$ bits each for fixed $\eta>0$. Neither the partition nor the function of the majorities is supplied. The same paper gives a limit on representing the remaining functions by changing the pins, even with access to every clique of the interaction graph.
* [Learning near the extremal-point bound](gate-rank/profiles.pdf) takes $2^{O(\log^2(2+L-H))}\operatorname{poly}(n,s,1/\epsilon)$ time, where $L$ is minimum exact size and $H$ counts minimal ones and maximal zeros. The learner needs neither value. When $L=H$ the [certificate algorithm](gate-rank/code/rank_lifts.py) uses at most $s$ leaves. The paper also gives an exact algorithm using disjoint restrictions on at most four free bits.
* [Proper learning via read-once formulas](gate-rank/monotone.pdf) recovers hidden gates with at most $c$ interchangeable slot classes each in $2^{O(c)}\operatorname{poly}(n,s)$ time. A rank comparison and a cutoff control all copies in the output. The paper also treats pair conflicts, uniform examples and approximate global symmetries.
* [Influences and short certificates](gate-rank/greedy.pdf) gives increasing targets on which the two choices together can force superpolynomially many ordinary leaves at fixed error, even with a sublinear exception budget. It does not give computational hardness for unrestricted learners.
* [Forgetting tests](gate-rank/restrictions.pdf) permits a different restriction to stand for the remaining function at each node. It gives a deterministic [exact learner](gate-rank/code/shadow.py) using subsets of monomials and an [approximate learner](gate-rank/code/residual.py) charging weighted disagreement. On one family a single set per remaining function suffices in polynomial time, while covering the actual tests can take a growing number of sets even at fixed error.
* [Learning from partial certificate lists](gate-rank/certificates.pdf) uses [a simple frequency split](gate-rank/code/fractional.py) to learn every increasing target of fixed threshold degree in polynomial time. The [composition algorithm](gate-rank/code/partial_gates.py) handles fixed-height hidden formulas with disjoint inputs and a fixed bound on each gate’s minimum fractional block sensitivity on all restrictions. The same paper gives a lower bound on mixing influence and complete-list frequencies.
* [Transversals and tree size](gate-rank/incidence.pdf) gives an [exact learner](gate-rank/code/incidence.py) for chordal bipartite incidence graphs of minimal certificates. The implementation can also pay for exceptional rows and columns. The padded transversal predicate from dualization can need exponentially many exact leaves in the SAT dimension even when both lists are subexponential and the uniform error of a constant is tiny.
* [Choosing restrictions](gate-rank/faces.pdf) gives a [randomized learner](gate-rank/code/faces.py) under a condition on sampling faces of the cube. For one increasing family it uses a single set per node at score at least $1/s$. A polynomial-size catalogue chosen independently of the target needs order $\log\log s/\log\log\log s$ sets at inverse-polynomial scores. This limits a method of finding representatives.

[Sources and arXiv bundles](gate-rank/README.md) · [Tests](gate-rank/code/README.md) · [Lean 4](gate-rank/lean/README.md) · [Verification and contributions](gate-rank/verification.md) · [Statement and reduction audit](gate-rank/literature.md) · [Remaining gap](gate-rank/research.md)

## Earlier parity-extension theorem

> **Status for citation (2026-12-16, parity-extension theorem).** We determine exactly the best correlation between small decision trees and sign functions that extend a fixed parity character on a subspace: it is t/2^k, where t is fixed by a binary-digit count. This result limits certain approaches to the open problem of properly learning decision trees in polynomial time (Blanc, Lange, Qiao and Tan, COLT 2022); it does not resolve it. The simpler s/2^k bound is prior work (cited as Lemma 3.7). Lean 4 checks supporting lemmas only. We have high confidence in the main theorem. This is an unrefereed preprint.
>
> Pinned commit: [`a74b354`](https://github.com/nazeeh111/open-mathematics/tree/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/23-decision-tree-learning) · Paper: [paper.pdf](paper.pdf) (blob `9e94614`) · [LaTeX source](paper.tex) · [How to cite](#cite)
>


The papers below give another SAT reduction and more restricted target classes.

## Signed subcubes and three simultaneous inputs

[Paper](three-inputs/intervals.pdf) · [LaTeX](three-inputs/intervals.tex) · [arXiv source](three-inputs/intervals.tar.gz) · [Two examples](three-inputs/) · [Lean 4](barrier/lean/SliceAcceptance.lean) · [Checks and credit](three-inputs/verification.md)

**Theorem 1.4 handles three simultaneous choices at a hidden width gate.** A path pays one for traversing an unmarked input of such a gate. Any number may be marked provided that each fixing of the rest leaves at most three of them relevant. For fixed width and bounded payment along paths, with the other increasing gates of at most logarithmic arity, the [learner](three-inputs/code/learner.py) takes polynomial total time. It uses only membership access and numerical bounds. Section 8 gives a family of height one where the earlier single-input rule needs unbounded height.

**Theorem 1.2 works with a different size parameter.** If a Boolean combination of a fixed number of increasing DNFs of fixed width has an exact signed subcube expansion with $M$ summands, the [alternation learner](three-inputs/code/alternate.py) takes polynomial time in $n,1+M,1/\epsilon$. One can always use $M=s$ for an $s$-leaf target. Even a much smaller expansion can suffice. The learner needs neither representation.

## Arbitrarily nested graph gates

[Paper](graph-gates/nested.pdf) · [LaTeX](graph-gates/nested.tex) · [arXiv source](graph-gates/nested.tar.gz) · [Run an example](graph-gates/) · [Learner](graph-gates/code/discovery.py) · [Lean 4](barrier/lean/EdgeGateAcceptance.lean) · [Checks and credit](graph-gates/verification.md)

**Theorem 1.2 removes the height condition below for width two.** A graph gate accepts when two selected vertices share an edge. Both this gate and its dual can occur at arbitrary arity and nesting. The learner also handles disjoint substitution, dominant tests with overlapping branches and arbitrary increasing gates of arity at most $d$. It needs only $n,s,\epsilon$ and membership queries. It writes one ordinary tree with uniform error at most $\epsilon$ in deterministic $2^{O(d)}\operatorname{poly}(n,s,1/\epsilon)$ time. The weakly proper convention allows more than $s$ output leaves.

The [weighted graph comparison](graph-gates/nested.pdf#page=3) permits the learner to move some tests earlier. [Theorem 4.4](graph-gates/nested.pdf#page=11) bounds the total cost of the different remaining problems by comparison with an arbitrary hidden tree. A [height-three example](graph-gates/code/examples.json) required 5,301 queries and gave an exact 3,078-leaf tree. [Two inexact runs](graph-gates/code/cutoff.json) check the actual uniform errors. [Proposition 8.1](graph-gates/nested.pdf#page=19) shows why the extra representation promise still matters. The general monotone milestone remains open.

## Hidden DNF and CNF gates

[Paper](weighted-gates/branching.pdf) · [LaTeX](weighted-gates/branching.tex) · [arXiv source](weighted-gates/branching.tar.gz) · [Learner](weighted-gates/code/marked.py) · [Run an example](weighted-gates/) · [Lean 4](barrier/lean/TollAcceptance.lean) · [Verification and contributions](weighted-gates/verification.md)

**Constructive partial result for Section 4.** Theorem 1.3 adds monotone $k$-DNF and $k$-CNF gates of arbitrary arity to disjoint substitutions, dominant tests and increasing gates of arity at most $d$. For fixed $k$ and logarithmic $d$, exact recovery of a hidden expression from membership queries takes polynomial time. To write an ordinary decision tree, mark any inputs at each width gate such that no minimal certificate of either sign contains two marks. A path pays one for each passage through an unmarked input at such a gate. When the maximum payment is bounded, the total time is polynomial in $n,s,1/\epsilon$ and the uniform error is at most $\epsilon$. The learner finds the marks itself.

The [weighted certificate bound](weighted-gates/branching.pdf#page=13) permits interleaved tests in the hidden comparison tree. In a [36-bit hidden example](weighted-gates/code/layered.json) the learner defers four children and returns an exact 67-leaf tree. The last family in Section 9 shows where the height guarantee stops.

## Disjoint substitution and variable comparisons

[Paper](hierarchies/substitution.pdf) · [LaTeX](hierarchies/substitution.tex) · [arXiv source](hierarchies/substitution.tar.gz) · [Algorithms](hierarchies/) · [Lean](barrier/lean/CrownAcceptance.lean) · [Verification and contributions](hierarchies/verification.md)

**Two constructive partial results for Section 4.** Theorem 1.2 allows arbitrary nesting of disjoint substitution, increasing gates of arity at most $d$ and tests of a position that dominates every other position. Each branch of such a test may regroup the same remaining variables. This includes positive weighted thresholds of unbounded arity. The [learner](hierarchies/code/scheduler.py) needs only membership queries. It recovers an exact expression and writes a tree of uniform error at most $\epsilon$ in deterministic time $2^{O(d)}\mathrm{poly}(n,s,1/\epsilon)$. It compares the number of internal nodes with two leaf children against an arbitrary hidden tree.

Theorem 1.3 gives a [second learner](hierarchies/code/controls.py) that can pay for groups of tests with pairs of opposite minimal certificates. If each nonconstant restriction admits a separating group of size at most $k$, it returns an exact ordinary tree in $2^{O(k)}\mathrm{poly}(n,s)$ time. One may also combine this search with Theorem 1.2 as a terminal procedure. Neither structural condition follows from a polynomial leaf bound. Proposition 10.2 exhibits a family with only quadratically many leaves for which both parameters are linear.

## Pivotal edges and variable comparisons

[Paper](comparisons/orders.pdf) · [LaTeX](comparisons/orders.tex) · [arXiv source](comparisons/orders.tar.gz) · [Algorithms](comparisons/) · [Lean](barrier/lean/CompareAcceptance.lean) · [Verification and contributions](comparisons/verification.md)

**Constructive partial result for Section 4.** Order two variables when changing $01$ to $10$ on them never lowers the value. Suppose the variables of an increasing function fall into $w$ such chains. The [sample learner](comparisons/code/pivotal.py) uses uniform labeled examples and returns at most $s$ leaves with error at most $\epsilon$ and probability at least $2/3$. A [second learner](comparisons/code/compare.py) uses membership queries to recover the target exactly with at most $H^w$ leaves, where $H\le s$ counts the minimal certificates of both labels. Both take polynomial time for fixed $w$.

The paper also treats approximate comparisons, selective recovery of repeated tests, optimal level counts under a common prefix order, and grouping by exchanges. [Wang, Appendix H](https://github.com/Lixiaoyiao/learning-theory-lean/blob/cb1a551860214020d9894b7d89ecf31aeef668ca/papers/09_cost_of_returning_decision_tree.pdf) already proves the bounded-occurrence corollary for arbitrary targets from examples and gives the small-influence pruning argument. The [finite Lean result](barrier/lean/Direct/CompareOutput.lean) connects estimation events to the size and error of the fitted tree in that case. These results leave arbitrary increasing targets open.

## Proper learning for monotone read-once compositions

[Paper](monotone/threshold.pdf) · [LaTeX](monotone/threshold.tex) · [arXiv source](monotone/threshold.tar.gz) · [Learner](monotone/code/oriented.py) · [Lean](barrier/lean/FanAcceptance.lean) · [Verification and contributions](monotone/verification.md)

**Constructive partial result for Section 4.** Suppose the increasing target has a tree of at most $s$ leaves and a read-once formula. Allow arbitrary increasing gates on at most $d$ inputs for fixed $d$ and gates counting at least $k$ successes among arbitrarily many inputs. Neither representation is supplied. The [learner](monotone/) uses only membership queries and returns an ordinary decision tree of uniform error at most $\epsilon$ in deterministic polynomial time in $n,s,1/\epsilon$. The output may be larger than $s$.

Theorem 3.1 identifies the formula. Theorem 5.1 constructs an exact evaluation strategy within a factor $8(d+1)$ of minimum tree rank. The threshold basis has a second conversion using sixth roots of unity, checked in Lean for normalized disjoint strategies. An unknown input-sign extension succeeds with probability at least $2/3$. The identification and general rank arguments have written proofs. Arbitrary monotone trees need not supply the disjoint gate structure required here.

## Random shifts and the cost of counting monomials

[Paper](random-shifts/shifts.pdf) · [LaTeX](random-shifts/shifts.tex) · [arXiv source](random-shifts/shifts.tar.gz) · [Checks](random-shifts/code/) · [Lean](barrier/lean/AnchorAcceptance.lean) · [Verification and contributions](random-shifts/verification.md)

Choosing which bits to read after a random shift can bias the point at which a certificate is needed. A 27-leaf conjunction contradicts [Bshouty and Haddad-Zaknoon, Lemma 13](https://doi.org/10.4230/LIPIcs.STACS.2022.17). [Theorem 1.1](random-shifts/) gives the sharp order of the corrected probability. Deleting monomials of degree at least $d$ has the same worst error rate over every field. One construction witnesses both lower bounds.

A single nonadaptive batch of membership queries suffices to train a program for a fixed tree of depth $O(\log^2(2s/\epsilon))$, and a related tester uses a query count independent of dimension. **Theorem 8.1** forces quadratic depth in $\log s$ at constant error for two rules based on monomial counts, allowing Boolean shifts. The output program can be exponentially more compact than its tree. The [kernel replay](https://github.com/nazeeh111/open-mathematics/actions/runs/50666833616/job/156341765529) covers the finite counterexample, path estimates, adaptive search and traversal from an exact coefficient table.

## Short formulas and one reliable polynomial region

[Paper](descriptions/tradeoff.pdf) · [LaTeX](descriptions/tradeoff.tex) · [arXiv bundle](descriptions/tradeoff.tar.gz) · [Checks](descriptions/code/) · [Lean](barrier/lean/ExplainAcceptance.lean) · [Verification and contributions](descriptions/verification.md)

How much does it help to know every coefficient of the target? In the [signed-term class](descriptions/) of binary degree $t$, set $\lambda=\lceil n/t\rceil$ and $A=\lambda\lceil\log_2(2+B)\rceil/t$ for the public description length $B$ in bits. The accuracy is $4^{-t}$ and the tree size bound is $4^t$. Every fixed cap on $A$ permits polynomial-time tree output. Finding just one nonzero polynomial support of degree below $t$ with at most $4^{-t}$ mass on the wrong label has a sharp cap at $1/\ln 2$ under the randomized grid-clique hypothesis, even with free choice of field and label. The conditional lower bounds extend Wang's construction.

The [Linux replay](https://github.com/nazeeh111/open-mathematics/actions/runs/50643133661/job/156267635985) checks the finite polynomial search with retained inputs, leakage, adaptive exposure and local recovery. The asymptotic reduction and leading constants are proved in the paper.

## First matches and the length of a decoded path

[Paper](first-match/matches.pdf) · [LaTeX](first-match/matches.tex) · [arXiv source](first-match/matches.tar.gz) · [Checks](first-match/code/) · [Lean](barrier/lean/FirstAcceptance.lean) · [Verification and contributions](first-match/verification.md)

For width $d$ on $n$ bits, scan until the $d$-th one and record the one positions. If fewer occur, record the full set. **Theorem 1.1** proves that for every budget of $t$ stopping indices, this example minimizes the mass covered by the $t$ most common indices. The result extends to first nonzero polynomial tests of degree at most $d$ over any common field. It determines a face-filling threshold for every number of vacancies.

**Theorem 5.1 and Proposition 6.1** show that the order $q\log Q/\log q$ of the path length for $q$ choices from $[Q]$, with $Q\ge q$, is optimal within the stated class of common tests and candidate lists. This limits a method of strengthening the conditional barrier. Wang’s Appendix U.2 already gives sharp fractional moments and the limiting example. The exact finite comparison and the applications are in the [new paper](first-match/). The general matrix argument is a written proof. The [kernel replay](https://github.com/nazeeh111/open-mathematics/actions/runs/50605253325/job/156149019556) covers the signed conjunction theorem, the signed minor recurrence and the finite decoding inequality, with scope detailed in the verification note.

## The cost of maximum-degree splits

[Paper](near-top/peak.pdf) · [LaTeX](near-top/peak.tex) · [arXiv source](near-top/peak.tar.gz) · [Tree simulation](near-top/code/phases.py) · [Verification and contributions](near-top/verification.md)

How large must a prediction tree be if every question uses a bit in a maximum-degree monomial of the current target? [Theorem 1.1](near-top/) gives the sharp worst-case log leaf count $\Theta(\min\{n,D^2\})$ at ordinary depth $D$. The lower bound permits changing fields, $\lambda D$ exceptions per path for fixed $\lambda<1$, and uniform advantage down to $2^{-\xi D}$ for some $\xi>0$. Allowing a term up to $g$ degrees below the maximum replaces $D^2$ by $D^2/(g+1)$. Theorem 1.2 also treats relative slack. [Lean](barrier/lean/PeakAcceptance.lean) checks the finite simulation guarantees and parts of the lower bound. Unrestricted learning allows other output trees.

## Splitting on high-degree monomials

[Paper](degree-splits/splits.pdf) · [LaTeX](degree-splits/splits.tex) · [arXiv source](degree-splits/splits.tar.gz) · [Compiler](degree-splits/code/compiler.py) · [Verification and contributions](degree-splits/verification.md)

A split may use any variable in a monomial of the restricted target whose degree is at least a $1/H$ fraction of the current degree, over any field chosen at that node. For fixed $H\ge2$, at constant uniform error below one half, the worst-case log leaf count is $\Theta(\min\{n,D\log D\})$. This holds even for balanced targets, allowing up to $\lambda D$ arbitrary exceptions per path for any fixed $0\le\lambda<1$. [Theorem 1.1](degree-splits/) also gives the dependence on advantage and a growing factor $H$. [Lean](barrier/lean/BandAcceptance.lean) checks the two simulation bounds and finite parts of the lower bound. A general learner may choose other splits or first approximate the target.

## Weak prediction under the uniform distribution

[Paper](weak-advantage/weak.pdf) · [LaTeX](weak-advantage/weak.tex) · [arXiv source](weak-advantage/weak.tar.gz) · [Exact checks](weak-advantage/code/) · [Verification and contributions](weak-advantage/verification.md)

[Theorem 1.1](weak-advantage/) extends Wang’s separate fixed-error implication. It suffices to achieve a specified advantage $2^{-D^{1-o(1)}}$ for ordinary depth-$D$ targets in time $2^{O(D)}$, even with a short formula supplied. The answer can be a partition into affine subspaces with affine predictions. Another version asks for a short set of coordinate pins at a random input. Both imply a fast constant-fraction solver on satisfiable binary constraint systems. The exclusion depends on an approximation hypothesis. [Lean](barrier/lean/WeakAcceptance.lean) checks the affine bound and finite parts of the extraction.

## Learning decision trees near maximum influence

[Paper](stability/stability.pdf) · [LaTeX](stability/stability.tex) · [arXiv source](stability/stability.tar.gz) · [Learner](stability/code/learner.py) · [Verification and contributions](stability/verification.md)

For dimension $(D-a+1)2^a-1$ the largest possible minimum influence at depth $D$ is $2^{-a}$. Near this value or near total influence $D$, the [exact learner](stability/) uses parity stability to limit the sets of queries in its search. The paper gives matching conditional time exponents in a growing range. The local problem permits a larger influence deficit. [Lean](barrier/lean/StabilityAcceptance.lean) checks the finite algorithms and parts of the transfer.

## Uniform proper learning with few relevant variables

[Paper](few-inputs/few.pdf) · [LaTeX](few-inputs/few.tex) · [arXiv source](few-inputs/few.tar.gz) · [Checks](few-inputs/code/) · [Verification and contributions](few-inputs/verification.md)

For targets of depth at most $D$ on $Dh$ relevant bits, [Theorem 1.2](few-inputs/) gives the matching time exponent $\min\{tw^2,D\log h\}$ in its stated range. The hidden terms have width at most $w$, with at most $t$ matches per input. Even if $h$ tends to infinity arbitrarily slowly, the lower bounds allow every relevant bit to have influence close to the maximum possible average. They also apply to finding a short approximate certificate at a random anchor. [Lean](barrier/lean/PoolAcceptance.lean) verifies finite parts of the shared parity construction and the influence estimate.

## Learning decision trees from overlapping terms

[Paper](bounded-overlap/overlap.pdf) · [LaTeX](bounded-overlap/overlap.tex) · [arXiv source](bounded-overlap/overlap.tar.gz) · [Code](bounded-overlap/code/) · [Verification and contributions](bounded-overlap/verification.md)

Suppose at most $t$ terms of width $w$ hold at each input. Even with the terms and their Boolean readout hidden, a learner can return an exact tree in $2^{O(tw^2)}\operatorname{poly}(n+1)$ time. The paper gives the leading constant $e/4$ for a specific splitting strategy as $w$ grows. The [Lean statement](barrier/lean/OverlapAcceptance.lean) checks the optimized finite depth bound, a randomized membership-query learner, and a sharp count for overlapping rules with an exceptional set.

For balanced targets of depth at most $D$, $n=s=2^D$, the exponent is conditionally optimal in the [stated range](bounded-overlap/). The lower bound permits a supplied disjunction or parity formula, all three algebraic expansions and every prime certificate through width $\lfloor D/\lceil\log w\rceil\rfloor$. The parity construction permits DNF or CNF output as well as trees and graph partitions. Theorem 7.1 gives a separate unconditional output-size example without a small-tree promise.

## Short certificates and the cost of learning balanced decision trees

[Paper](normal/normal.pdf) · [Standalone LaTeX](normal/normal.tex) · [arXiv source](normal/normal.tar.gz) · [Code and checks](normal/code/) · [Verification and contributions](normal/verification.md)

**Unconditional bounds.** For binary degree $a$, at most $(a+2)^t$ inclusion-minimal forcing patterns have width at most $t$, counting both labels. The [listing algorithm](normal/code/weighted.py) takes $(a+3)^t\operatorname{poly}(n,M)$ time from $M$ binary monomials. At $t=a$ the maximum is within a constant factor of $a^a$. For depth $d$ we determine the exact maximum for any pair of pin weights. This gives a [correction to a simultaneous explanation bound](normal/verification.md#one-input-versus-all-inputs) and separates it from the maximum at a single input.

**Learning consequences.** The [new paper](normal/) separates two output requirements for hidden unambiguous formulas. Exact DNF learning takes $2^{O(w\log(w+1))}\operatorname{poly}(n)$ time at width $w$, while the corresponding tree upper bound has exponent $O(w^2)$. Under the randomized grid-clique hypothesis the exponents are optimal in the stated regimes, even for approximation. The tree obstruction holds with the formula, three algebraic expansions and all short prime certificates supplied. A [separate formal theorem](barrier/lean/PredicateAcceptance.lean) covers large predicates, the simultaneous guarantee over all accurate output trees and two attempts on a single public oracle.

These are unrefereed results. The [Linux replay](https://github.com/nazeeh111/open-mathematics/actions/runs/49987949208/job/154084424900) checks the finite results. The [verification record](normal/verification.md#formal-verification) distinguishes them from the bit-cost analyses and asymptotic hypotheses.

## Width threshold

**A sharp width threshold for uniform proper learning** (unrefereed author claim)

[Paper](quadratic/quadratic.pdf) · [LaTeX](quadratic/quadratic.tex) · [arXiv source bundle](quadratic/quadratic.tar.gz) · [Code](quadratic/code/) · [Lean and verification scope](quadratic/verification.md) · [Literature](direct/literature.md)

A randomized polynomial-time solution to [Blanc, Lange, Qiao and Tan’s Open Problem 1](https://proceedings.mlr.press/v178/open-problem-blanc22a.html) would find satisfying assignments for every satisfiable $m$-variable 3-CNF $F$ in time

$$
2^{O(m/\log m)}\operatorname{poly}(|F|).
$$

This implication is unconditional. The search checks each proposed assignment. The negative conclusion uses **only** [Li’s length hypothesis at rate $3/4$](https://hexagonmath.org/pdf/2610.00613v2#page=11). The [direct proof](direct/) removes the earlier Label Cover assumption. It allows every adaptive query and any explicit output tree the learner can write. Balanced targets with $s=n$ and error $1/n$ already suffice.

The [width theorem](quadratic/) strengthens this conclusion for balanced targets of depth at most $\log_2 n$. For each fixed $C$ the [deterministic algorithm](quadratic/code/nonadaptive.py) learns an exact tree in polynomial time if the target admits an unambiguous DNF of width at most $C\sqrt{\log n}$. The formula may be hidden. Replacing $C$ by any factor tending to infinity gives conditional hardness at error $1/n$. This holds with the formula and three expansions supplied together, even allowing [partitions into graphs of arbitrary functions](quadratic/verification.md) as output.

The [adaptive learner](quadratic/code/learner.py) has a [formal query program](barrier/lean/LearnAcceptance.lean) with an exact success count bound. There is also [one nonadaptive query table](barrier/lean/ExactAcceptance.lean) for all targets in the width class with an unrestricted decoder. The paper proves the running time of the efficient algorithm separately. The [finite graph separation](barrier/lean/WindowAcceptance.lean) is now verified from the cyclic tests through the bound on the number of graph parts, with [explicit constants and verification limits](quadratic/verification.md#uniform-separation-for-nonlinear-graph-partitions).

## First logarithmic-depth construction

**A conditional barrier at depth $\log_2 n$** (author claim, not independently reviewed)

[Paper](log-depth/log-depth.pdf) · [LaTeX](log-depth/log-depth.tex) · [arXiv source bundle](log-depth/log-depth.tar.gz) · [Code](log-depth/code/) · [Lean and verification scope](log-depth/verification.md)

The [logarithmic-depth construction](log-depth/) fixes the depth at most $\log_2 n$ independently of the output polynomial. It allows labeled affine partitions as output. The learner can receive four exact descriptions together in $n^{o(1)}$ bits, including an unambiguous DNF of width $O(\sqrt{\log n}\,(\log\log n)^{3/2})$, the Walsh expansion and both multilinear polynomials.

A cover gives a short list of candidates. [Three rounds of tests](log-depth/code/oracle.py) reduce the list to at most one owner, so only one full event needs to be checked. To recover a cover from an accurate prediction, the [affine refinement](log-depth/code/affine.py) makes some signals identically zero while retaining enough free bits to force a missed event. The [Lean batch theorem](barrier/lean/GateAcceptance.lean) checks the individual test and its counting bound. The depth and time analysis are proved in the paper.

## Direct reduction from exact SAT

[Paper](direct/direct-sat.pdf) · [LaTeX](direct/direct-sat.tex) · [arXiv source bundle](direct/direct-sat.tar.gz) · [Code](direct/code/) · [Lean and verification scope](direct/verification.md)

* A [local test](direct/code/local_tests.py) asks whether one message jointly realizes the masks and clauses. A [small cover](direct/code/witness.py) exposes linear relations that let the decoder search for a satisfying assignment.
* [Row comparisons and pointers](direct/code/pointers.py) produce a public Boolean function on independent fair bits. With nonempty incidence, a sufficiently accurate tree within the size cap exposes a cover at a shallow zero leaf. The [interface test](direct/code/test_interface.py) uses a larger tree with repeated tests, ignored coordinates and error exactly $1/n$.
* A [signed version](direct/code/signed.py) admits the full Walsh expansion, the real polynomial and the binary polynomial as simultaneous inputs. The lower bound extends to labeled partitions into graphs of arbitrary functions of the free coordinates. A [second comparison round](direct/code/depth.py) permits depth at most $\omega(n)\log n$ for any factor tending to infinity.

Both reductions leave constant-error learning open. The [two-level construction](quadratic/) removes the output-exponent dependence at logarithmic depth for nonlinear graph output. At fixed dyadic bias, the earlier [mean-depth learner](barrier/code/threshold.py) and the new reduction give a sharp threshold under Li’s hypothesis. It is three for balanced functions.

The [mixed-depth audit](direct/mixed-depth.md) checks the published greedy theorem separately. Nothing about the split rule is assumed of the learner in the SAT reduction.

## Embedding unrestricted targets

[Sharp simultaneous approximation of small trees by disjoint XORs](profile/disjoint-xor.pdf) (author claim, not independently reviewed; Frontier: unproven, plausible) · [LaTeX](profile/disjoint-xor.tex) · [arXiv source](profile/disjoint-xor.tar.gz) · [Results and checks](profile/)

A single balanced target with $N=q^3$ leaves allowed, for $q$ a power of two, can depend on at least $N-q^2-q+1$ bits and resist approximation at every width. The best XOR of functions on disjoint sets of at most $b$ bits each then has error within $O(N^{-1/3})$ of $(1-b/N)/2$. This order is optimal even against two factors. At general dimensions a second term depends on the distance to the nearest power of two. The [twelve-leaf construction](profile/code/phase.py) gives an explicit part of the limiting curve.

A learner on these targets at error $1/N$ would solve the unrestricted learning problem. Each query takes at most one original membership query. The [formal transfer](barrier/lean/ProfileAcceptance.lean) checks the dimension and tree budget, balance and decoding probability $47/64$. The [earlier replay](https://github.com/nazeeh111/open-mathematics/actions/runs/49512526298/job/152430682656) checked 1,793 safe declarations in 71 modules. The [logarithmic-depth paper](log-depth/log-depth.pdf) shows that the cubic construction can also retain the exact depth $\log_2 N$ under the same SAT hypothesis. The analytic approximation bounds and complexity claims are proved on paper.

## Earlier gap constraint reduction

**Conditional hardness for the full model · 12 December 2026** (author claim, not independently reviewed)

[Paper](barrier/uniform-learning.pdf) · [LaTeX](barrier/uniform-learning.tex) · [arXiv source archive](barrier/uniform-learning.tar.gz) · [Code and proofs](barrier/) · [Literature check](barrier/literature.md)

A polynomial-time weakly proper learner in [Blanc–Lange–Qiao–Tan Open Problem 1](https://proceedings.mlr.press/v178/open-problem-blanc22a.html) would give a randomized algorithm for a gap problem on binary constraints with $N$ variables over any fixed alphabet. Its running time would be $2^{O(N/\log N)}$ times a polynomial in the input length. The reduction answers every adaptive membership query from one public Boolean function. The only distribution used for the learning error is uniform on the raw bits.

Under [Li’s length hypothesis at rate $3/4$](https://hexagonmath.org/pdf/2610.00613v2#page=11) and the [small-soundness linear-size Label Cover conjecture](https://arxiv.org/pdf/2403.02212v2#page=12), this rules out the requested polynomial-time learner. It holds even with balanced targets of leaf budget $n$ at accuracy $1/n$, allowing any polynomial number of output leaves. Both assumptions are conjectural. The argument does not exclude a constant-error learner or prove unconditional hardness.

The barrier persists even if the learner is given the [full Fourier expansion](barrier/code/spectrum.py), a [short DNF or a low-degree polynomial over the binary field](barrier/code/formulas.py), in separate constructions. The output may use arbitrary parities in its tests, or consist of a partition into labeled affine subspaces. In the other direction, the [new address embedding](barrier/code/address_frontier.py) reduces arbitrary learning to balanced $n$-leaf targets with nearly all variables relevant, asymptotically as far as possible from disjoint XORs at every width.

For targets with a fixed probability $m/2^t$ of label one, with $m$ odd and $0<m<2^t$, the paper gives a polynomial learner up to mean depth $2+2^{1-t}$ and conditional hardness for every larger constant at some accuracies. The threshold for balanced targets is three. The [small-excess learner](barrier/code/threshold.py) respects the original leaf budget.

The [verification record](barrier/verification.md) distinguishes the mathematical proof, [Lean implication for all large instances](barrier/lean/Barrier/Uniform.lean) and small-instance replays. Appendix A checks the mixed-depth greedy claims against their published hypotheses, including the joint error and size guarantee for the stated sampling conventions. The lower bound for general learners uses a separate construction.

## Earlier investigations

The following material records the earlier results in their original scope. References below to what remained open refer to those investigations.

**Status on 3 December 2026 — partial result.** The general polynomial-time learner and an applicable hardness barrier remain open in this investigation.

[Compiling disjoint XOR factors under a query deadline](xor-deadlines.pdf) gives a tolerant hidden-factor learner and embeds every small-tree target into one separated from bounded-block XORs. The unrestricted problem is open. [LaTeX](xor-deadlines.tex) · [Learner](code/xor_blocks.py) · [Lean scope](lean/XorDeadlines.lean). Reproduce from this directory with `python3 code/check_xor_deadlines.py`, `python3 -m unittest discover -s code -p "test_xor*.py"` and `(cd lean && nstack-extra lean XorDeadlines.lean)`.

Section 5 recovers a tree for the original target by retaining paths that queried the selected payload bit in every gadget. At zero error, each independent address gadget with $m$ data bits multiplies the optimum leaf budget by exactly $2m$. At positive error the lower bound loses a factor two in size and a factor four in the error argument, uniformly in the number of gadgets. [Decoder](code/xor_padding.py) · [Finite checks](code/test_xor_padding.py).

## Learning after hidden restrictions to bounded degree

If fixing some unknown $k$ coordinates always leaves degree at most $r$ over the binary field, a proper learner runs in polynomial time for fixed $r$ and logarithmic $k$. For affine residuals the learner recovers the function exactly on success. A local-correction variant tolerates a quantified distance to this structural promise.

General learning reduces to targets at least $3/64$ far from every function with even the paper’s larger fixed linear backdoor to logarithmic degree. Section 4 also computes the exact fixed-error leaf-count exponent for one-variable YES instances of a syntactic SAT backdoor reduction. [Paper](degree-backdoors.pdf) · [LaTeX](degree-backdoors.tex) · [Learners](code/degree_backdoor.py) · [SAT and lookup checks](code/backdoor_tribes.py) · [Lean scope](lean/DegreeBackdoor.lean).

Section 2 improves the noise tolerance to $c_r\epsilon/\max(1,k)^{r+1}$ by coloring the variables and correcting derivative witnesses on small unions of color classes. The [affine implementation](code/color_backdoor.py) includes a version that does not need the noise level. The general fixed-degree bound uses the Reed–Muller test in the proof. On a four-bit example the minimum leaf count rises from nine to ten when every split must belong to a current maximum-degree term. [Checks](code/test_color_backdoor.py) · [Lean calculation](lean/DegreeBackdoor.lean).

Run `python3 -B -m unittest -v test_degree_backdoor test_color_backdoor test_backdoor_tribes` from `code/`. The tests exercise small inputs and the decoder with a simulated learner. The large lookup parameters are for the asymptotic reduction.

## Hitting Set encodings and membership queries

Section 5 of the [parity extensions paper](paper.pdf) gives a direct extractor for short hitting sets when an unknown common weighting makes the signed label nearly balanced on all specified blocks. Its squared-imbalance threshold is sharp: every individual bias can be tiny while no supported Fourier frequency meets every block. General learning reduces to targets at that boundary. [Extractor and weighted-value estimate](code/block_balance.py) · [Tests](code/test_block_balance.py) · [Lean finite example](lean/BlockBalance.lean).

Section 6 combines several short Fourier supports. With a comparator of correlation $\gamma$ and worst individual squared bias $b$, each greedy step leaves at most a $4b/\gamma^2$ fraction of the remaining edges. In the preceding rail example, two distinct rail supports suffice. A different product of ternary not-all-equal functions gives an all-target reduction in which the necessary number of supports grows, despite vanishing bias on every fiber. [Greedy cover and product construction](code/block_multihit.py) · [Tests](code/test_block_multihit.py).

Run `python3 -B -m unittest -v test_block_balance test_block_multihit` from `code/`. The hitting-set extractor returns a combinatorial witness. A polynomial-time learner for arbitrary targets remains open.

## Approximating an oracle by pinning coordinates

A global assignment of some coordinates gives a directly queryable proxy target. Its optimal worst-case exact depth at retained error $e$ is of order $\log^2(s)/e$ on the exhibited parameter range. Some explicit $s$-leaf targets retain exponentially many Fourier terms in that depth after every accurate pinning. An arbitrary learning instance reduces to this family of resistant targets. [Paper](coordinate-pinning.pdf) · [Source](coordinate-pinning.tex) · [Construction, pin sampler and reduction](code/restriction_compiler.py) · [Tests](code/test_restriction_compiler.py) · [Lean scope](lean/Pinning.lean).

Three complementary membership queries bypass this example. Even with a hidden coordinate permutation, the learner identifies the selector bits by flip influence and compiles the remaining affine parities into an ordinary tree. On a different family, for every balanced coordinate cut a two-party protocol needs $\Omega(\log S)$ communicated bits at constant uniform error; here $S$ is the tree budget. General learning reduces to targets with this property. [Construction and compiler](code/two_party_probes.py) · [Tests](code/test_two_party_probes.py). The full $q=8$ compiler has at least $2^{29}$ selector assignments; the tests exercise its stages separately.

Run `python3 -B -m unittest -v test_restriction_compiler test_two_party_probes` from `code/`. The finite checks cover two-point fields and at most two planes. The companion [Fourier compilation paper](fourier-compilation.pdf) treats a different obstruction involving the tree size of a function given by its exact Fourier expansion.

## Average depth and greedy induction

A guard on a rare branch gives a uniform counterexample to its Theorem 1.1 size bound. In the unrestricted learning problem, a learner for mean depth at most $2+N^{-a}$ at every accuracy would suffice for any fixed positive integer $a$. At requested error $\epsilon$, mean depth at most $2+\epsilon/32$ admits a polynomial-time learner. [Paper](average-depth.pdf) · [Source](average-depth.tex) · [Learner](code/depth_two.py) · [Tests](code/test_depth_two.py) · [Lean arithmetic](lean/AverageDepth.lean).

Section 2 yields a learner with runtime $\operatorname{poly}(n,1/\epsilon)\exp(O(R\log(R+2)))$, where $R=\max(1,\eta/\epsilon)$ and $2+\eta$ is the supplied mean-depth bound. A separate [executable learner](code/excess_depth.py) takes $\operatorname{poly}(n,1/\epsilon)\exp(O(R^2))$ time. The [precision-dependent guard reduction](code/precision_guard.py) shows that a polynomial learner allowing ratios as large as any fixed positive power of dimension would suffice, even with two further simultaneous small-depth promises. With the comparator’s mean depth at most three, the population greedy leaf count reaches $\exp(\Omega(1/\epsilon^2))$ along a sequence of accuracies, matching the replacement upper bound in the exponent. The guarded parity example also contradicts the specific population-greedy size estimate used on page 44:35 of [ITCS 2020](https://doi.org/10.4230/LIPIcs.ITCS.2020.44). The existential learning question in that theorem requires a separate argument.

Run `python3 -B -m unittest -v test_depth_two test_excess_depth test_precision_guard` in `code/` for the three average-depth suites. The sharper runtime uses the published agnostic learner as a subroutine in the proof.

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean verification scope](lean/README.md)

The July 2026 testable proper learner runs in $(n/\varepsilon)^{O(\log(s/\varepsilon))}$ time and uses the almost-polynomial uniform learner as an ingredient. [Bun, Desai and Ferreira Pinto Jr., Theorems 4.13–4.15](https://arxiv.org/html/2607.15645v1#S4.SS3.SSS3).

The [influence-ranking paper](adaptive-greediness.pdf) also tests recursive randomized splitting. With locally independent choices that give higher-scoring coordinates at least as much probability as lower-scoring ones, polynomially many proposals and arbitrary pruning still fail on the gate family at error 1/32. This covers ordinary influences and the specified near-unit noisy scores. [Exact score checks](code/test_random_splits.py) · [Lean probability-mass comparison](lean/RandomSplit.lean).

Section 6 of the [same paper](adaptive-greediness.pdf) compares optimal adaptive purity lookahead to paired queries on a coded addressing family. Depth up to $(1/2-o(1))\log_2 s$ can still force memory-first splits and superpolynomial leaf count. On this family a deterministic learner recovers a signed hidden address function exactly, even when the coordinate roles are unknown. [Learner](code/coded_address.py) · [Tests](code/test_coded_address.py) · [Lean squared-bias identity](lean/Lookahead.lean).

## Recovering nonlinear routing paths

*Status: author claim, not independently reviewed (INV-060).*

When different routing leaves select distinct signed parities from a separate hidden pool, an input's sensitive coordinates index a Fourier coefficient whose magnitude equals its leaf probability. Equal-magnitude neighbors reveal the routing path up to extra payload coordinates. The algorithm is polynomial when each tag has logarithmically many equal-depth neighbors. For distinct signed literals, first and second moments of uniform examples suffice. Coded addresses show why the gradient need not index any nearby nonzero coefficient on a general small tree. [Paper](spectral-paths.pdf) · [LaTeX](spectral-paths.tex) · [Both learners](code/spectral_paths.py) · [Tests](code/test_spectral_paths.py) · [Lean identity](lean/SpectralPaths.lean).

The reduction in Section 3 applies to every target. With one original membership query per padded query, it produces a polynomial-size tree whose sensitivity set is farther than $\lfloor\log_2 N\rfloor$ from every supported Fourier frequency except on mass $N^{-3}$, under each restriction fixing at most that many bits. A learner for these targets would solve the full problem. [Reduction and decoder](code/gradient_padding.py) · [Restricted-cube tests](code/test_gradient_padding.py).

Section 7 also rules out minimizing the expected residual Fourier norm over those lookahead trees, including discounted norms. A separate hidden gate gives an exponential query lower bound for distinguishing norm one from norm linear in the leaf budget. Its small uniform mass explains why that estimation lower bound does not establish learning hardness. [Finite spectral checks](code/test_spectral_splits.py).

## Conditional hardness for overlapping search

The [overlapping-search paper](overlapping-search.pdf) ([LaTeX](overlapping-search.tex)) gives a deterministic reduction from multicolored Clique. Assuming no bounded-error randomized fixed-parameter algorithm for Clique, even inverse-polynomial uniform error is hard for searching an explicit cover with a promised short exact tree. Every input has a witness. Several witnesses can be valid on the same input, and the construction supplies no membership oracle for a single-valued short-tree selector. Section 6 shows that efficiently sampling any sufficiently accurate short-tree selection rule on these YES instances would itself find a clique. The same obstruction covers approximate public simulation of its indexed-parity encoding. Section 7 treats a structural decoder that must report an edge whose coordinates its tree tests. Noisy influences sample a coordinate from any group that every accurate tree must test. At inverse-polylogarithmic error this already gives fixed-parameter Clique for such encodings. The Boolean learning question remains open.

[Cover and decoder constructors](code/overlap_gadget.py) · [Coordinate sampler](code/structural_coordinate.py) · [Exact three-bit checks](code/test_structural_coordinate.py) · [Adaptive sampling check](code/test_overlap_tilt.py) · [Lean transcript inequalities](lean/OverlapSoundness.lean). Run `python3 -B -m unittest -v test_overlap_gadget test_overlap_tilt test_overlap_totality test_selector_extraction test_structural_coordinate` in the code directory and `nstack-extra lean OverlapSoundness.lean` in the lean directory. The parameterized reduction and probability bounds are proved in the paper.

## A necessary consequence for explicit partition search

The [cell-search paper](cell-search.pdf) ([LaTeX](cell-search.tex)) shows that a polynomial-time learner for Boolean-output trees would also properly learn trees with many output labels. The decoder uses disjoint parity blocks and returns one ordinary tree. The Boolean learner is a prerequisite of the reduction. It also proves that choosing the first valid row–column position in an instance-independent order can require superpolynomial leaf count at inverse-polynomial uniform error, even with a singleton hitting set. A random independent order has the same obstruction. The paper checks a direct Boolean coloring of the Mertz–Pitassi–Wei proof-search witnesses. Compatible colors on a total cover give a tree of at most four whole-block queries, which can already be learned in polynomial time.

Applied to an explicitly listed disjoint cover of the cube promised to have a short identifying tree, the reduction would find a polynomial-size tree that certifies the correct cell or abstains, with abstention mass at most ε. Equivalently, on an unsatisfiable hitting CNF it certifies a violated clause on that mass of inputs outside the abstentions. Exact tree-like proof-search hardness does not establish a lower bound for this partial guarantee.

The paper also checks a candidate estimator of error plus a per-leaf charge. Five subcubes suffice for a three-bit antipodal predicate, while an exact tree needs six leaves. On independent XOR copies, the arbitrary-partition value tends to zero while the ordinary-tree value stays bounded below at uniform error and inverse-polynomial leaf price. Any successful estimator needs additional information about hierarchical splits.

[Encoder, decoder and cell verification](code/indexed_labels.py) · [Indexed-label tests](code/test_indexed_labels.py) · [Priority-selector tests](code/test_priority_witness.py) · [Lean counting lemmas](lean/PriorityWitness.lean) · [Witness-color checks](code/test_witness_colors.py) · [Partition-cost checks](code/test_partition_penalty.py) · [Lean pairing proof](lean/IndexedLabels.lean). The binary learner passed to the tested reduction is a finite fixture. The algorithm, probability bounds and proof-search implication appear in the paper.

## What tolerant spectral values measure

*Status: author claim, not independently reviewed (INV-061).*

A soft-threshold Fourier objective for real predictors is additively estimable from membership queries. Two four-bit quadratic functions have identical Fourier magnitudes at every mask, yet their repeated XORs have approximate tree-size exponents 3 and 3.5 per copy. The difference persists when the estimator sees all magnitude tables under fewer than one parity block's worth of pins. Thus these values cannot implement the sufficient tree-value estimator. [Paper](tolerant-spectrum.pdf) · [LaTeX](tolerant-spectrum.tex) · [Estimator](code/fourier_value.py) · [Tests](code/test_fourier_value.py) · [Lean checks](lean/TolerantSpectrum.lean).

Section 4 computes the exact leaf budget required on the YES side of an XOR reduction. Widening the parity blocks cannot increase the asymptotic exponent gap against that exact budget. A balanced rare-event example also shows why a growing expected-depth gap alone does not supply uniform NO soundness at polynomial repetition counts. [Exact lift checks](code/test_exact_lift.py).

## Learning from tolerant tests

The [blockwise reduction](tolerant-blocks.md), now included in the [revised projection paper](diagonal-projections.pdf) ([LaTeX](diagonal-projections.tex)), shows that a polynomial-time tolerant tester with any fixed constant enlargement of the leaf budget suffices for unrestricted weakly proper learning. The revised paper also gives a value-only condition: a constant-factor estimate of the minimum of uniform error plus a given per-leaf penalty would suffice. This estimate is needed only on restrictions of targets with a known outer leaf bound. A polynomial-time estimator remains open.

The [compiler interfaces](code/bicriteria_compiler.py) adapt tester verdicts or penalized-risk values to the [existing prefix planner](code/tester_blocks.py), including sampling and confidence allocation. The [tests](code/test_bicriteria_compiler.py) include 512 three-bit configurations with estimates at opposite permitted endpoints. [Lean](lean/MacroBudget.lean) checks the finite budget accounting. The new grouped-parity construction in the paper gives an alternative proof that separate local size verdicts cannot implement the tester, even at constant uniform error and with any fixed size factor. [Finite checks](code/test_grouped_address.py)

## Common and separate fits on projected truth tables

A [projection study](diagonal-projections.pdf) ([LaTeX](diagonal-projections.tex)) reduces uniform learning to a finite search for one common tree. Randomly identify the original coordinates with signed literals on a logarithmic number of bits and query the resulting truth tables. With high probability, every bounded-size tree consistent with all tables approximates the target. The number of queries and stored labels is polynomial in the original parameters and the proposed output budget. Finding that common tree efficiently remains open.

Fitting each table separately loses the guarantee. A hidden permutation of the addressing function makes polynomially many fixed-budget tests accept even when every tree at that budget fails the global error threshold. The proof applies to arbitrary prechosen signed identifications at inverse-polynomial accuracy, and gives a constant-error example for independent uniform colorings. It leaves algorithms that combine information across tables unrestricted.

[Panel acquisition and candidate checks](code/diagonal_panels.py) · [Reproduction tests](code/test_diagonal_panels.py) · [Lean certificate](lean/DiagonalPanels.lean). The tests include all 51,104 signed panels in the stated small cases. Lean checks the shallow-leaf and aggregate error counts under explicit finite hypotheses. The matching and perfect-hash arguments are proved on paper.

## A limit on converting Fourier expansions to ordinary trees

The [Fourier compilation paper](fourier-compilation.pdf) ([LaTeX](fourier-compilation.tex)) analyzes the classical iterated ternary not-all-equal function on uniformly random input bits. Its depth-k formula has degree 2^k and an exact Fourier list of bit length exp(O(2^k)). Even at error 1/16, every ordinary tree for it has at least exp(Ω((41/20)^k)) leaves. The proof controls how much fixing an arbitrary set of input bits can bias the output.

This rules out a compiler with tree size polynomial in the Fourier list length and exponential degree alone. The BLQT learner also receives the small-tree target promise. That promise still has to be used to prove a polynomial runtime. [Exact restriction tests](code/test_nae_compilation.py) · [Lean corner certificate](lean/NAEPotential.lean). The tests independently enumerate 19,713 small restrictions and check the dynamic program through depth five. The axiom-free Lean certificate checks the 27 corners of the rational potential inequality. The extension to the full cube, the limiting argument and the tree-size lower bound are proved in the manuscript.

## Reducing the general problem to targets with persistent relevance

The [address-mask paper](address-mask.pdf) (author claim, not independently reviewed) ([LaTeX](address-mask.tex)) shows that a polynomial-time learner for the following promised targets would solve the original problem. In dimension N, fix any floor(log₂ N) or fewer bits. Every free bit still has influence at least 1/N, every double flip changes the target with probability at least 1/N, and every swap of distinct free coordinates changes it with probability at least 1/(2N).

The reduction works for every original target. Two independent encoded lookups mask the labels. A membership query to the masked target needs one original query. Restricting a learned tree and removing the mask multiplies its leaf count by at most four. The paper proves the success and runtime bounds. The existence of a polynomial-time learner for this promised class remains open.

[Mask and recovery driver](code/address_mask.py) · [Tests](code/test_address_mask.py) · [Lean certificate](lean/AddressMask.lean). Five tests check matrix distance, rank after restrictions, address transformations and the tree decoder. A seeded 16-row, 128-column matrix has minimum row-combination weight 36 against the required 19. The recovery driver accepts a learner as an argument. Its end-to-end toy test uses exhaustive lookup. The deterministic matrix construction and the full learning equivalence have written proofs.

## Proper learning of hidden linear sketches

The [linear-sketch proof](linear-sketch.md) gives a membership-query learner with ordinary coordinate-tree output and time polynomial in the dimension, target size, inverse error and 2^k, where k is the hidden sketch rank. It also gives polynomial-size predictors for correlated affine encodings of the edge-indicator hardness construction, with separate bounds for repeated unpadded factors and a single padded factor. Addressing functions require large sketch rank even to approximate.

## Testing the edge-indicator hardness construction on uniform bits

The [edge-encoding analysis](uniform-edge.md) shows why biasing vertex flags can make edges frequent enough to sample yet destroy the small-tree YES promise. It gives exact and approximate leaf bounds for independent XOR copies, and a density test for a class of attempted reductions. The full uniform-distribution hardness question remains open.

## Uniform-error cost of XOR padding

The [XOR transfer note](xor-transfer.md) analyzes a transformation that can be applied to any target. It bounds the error and size of a tree decoded after removing known XOR factors. For a fixed Boolean function repeated on independent uniform blocks, the asymptotic base-two logarithm of the approximate XOR tree size per block equals the minimum average depth of an exact tree for one block. For majority of three the rate is 5/2. The note states the numerical soundness condition a computational hardness reduction would still need to establish.

## Approximate certificates and learning from path hints

[Low-cost local certificates](conflict-hints.pdf) proves a harmonic cost bound relative to the exact fractional certificate at any anchor. It also embeds arbitrary targets in a family where the union of all locally minimal conflicts still omits necessary path coordinates. [Source](conflict-hints.tex) · [Algorithm](code/conflict_hints.py) · [Tests](code/test_conflict_hints.py) · [Lean scope](lean/ConflictHints.lean). Run `python3 -m unittest discover -s code -p test_conflict_hints.py` and `(cd lean && nstack-extra lean ConflictHints.lean)`.

The [path-advice note](path-advice.md) gives a membership-query algorithm for finding an approximately monochromatic subcube around an input and bounds its width using the input's certificate size and the target's leaf count. A second algorithm compiles unordered, partially corrupted training hints into an ordinary tree if most hints contain paths of one accurate comparator. On the XOR of r majority-of-three blocks, the local certificate procedure omits required path coordinates or disagrees in label with every comparator on a fraction at least (1−(3/4)^r)/2. These results leave the unrestricted proper-learning question open.

## Learning by testing which variables survive a split

The [support-overlap analysis](support-overlap.md) gives an ordinary-tree learner when every restriction admits a split with at most k shared relevant variables, or has at most k variables left. The tree has at most (max(n−k,0)+1)2^k leaves. Two independent addressing functions combined by XOR show why this does not give a polynomial bound for every small tree. The same note gives the exact worst-case success probability for recovering a high-coverage collection of exact monochromatic subcubes of a hidden point function. This identifies a query obstruction in the leaf-discovery route of the first paper.

[Python learner](code/overlap.py) · [Tests](code/test_overlap.py) · [Lean protocol bound](lean/CertificateSearch.lean)

## An ordinary-tree learner using joint queries

The [joint-query paper](joint-queries.pdf) ([LaTeX](joint-queries.tex)) gives a constructive response to the influence lower bound below. It finds groups of coordinates by testing paired flips and swaps, then searches over block parities and counts. Its output is an ordinary tree. Given any s-leaf target, the proof bounds its uniform error by ε and its size by 9s/4 on the success event. The time bound has an additional factor R equal to the number of possible block states.

For every hidden coordinate permutation of the gated-parity family below, R is polynomial in the minimum realizing tree size. The method needs no gate order or block labels. On addressing functions, its implemented recurrence visits superpolynomially many states despite the existence of a linear-size tree. Thus this approach overcomes the specific influence-ranking obstruction and leaves the unrestricted runtime question open.

[Implementation](code/orbit_learner.py) · [Tests](code/test_orbit_learner.py) · [Lean defect bound](lean/OrbitLearning.lean). The public entry point is `learn_from_queries(n, oracle, epsilon, size)`. The oracle receives an integer encoding an n-bit input and returns −1 or +1. The returned tree supports `tree(x)` and `tree.leaves()`. Five tests cover exact and sampled optimization, including a 192-case comparison against unrestricted optimal trees and an end-to-end call without a supplied partition.

## A fixed-error obstruction to adaptive influence rankings

A second [paper](adaptive-greediness.pdf) ([LaTeX](adaptive-greediness.tex)) tests the split schedule suggested in Section 3 of the COLT open problem. There is an explicit family with trees of size at most exp(O(h log log h)). At error 1/32, allowing arbitrary splits for the first O(log s / log log s) levels and then selecting only from a constant number of top-influence variables requires exp(Ω(h²)) output leaves. The theorem even permits adaptively placed exceptions and additive tolerance 1/(128h) in ranking. Consequently every polynomial-size accurate tree for the family has a path with more than h/2 splits outside the top h/2. The joint-query paper above learns this particular family efficiently. A polynomial-time method for arbitrary targets remains open.

The proof counts queries into previously untouched fallback conjunctions. The first query into such a conjunction competes with a separate parity block in each layer whose gate has not yet been touched. Six [Python tests](code/deferred_greedy.py) check components and small cases, including 2,448 exact influence comparisons for fresh fallback tribes. The [Lean file](lean/GreedyGate.lean) formalizes the finite counting arguments under explicit hypotheses. The probability and Boolean influence arguments are given in the paper. The gated-parity and tribes constructions build on [Blanc, Lange and Tan](https://arxiv.org/abs/1911.07375). Priority for the adaptive extension is unestablished.

## Parity extensions and coding hardness

A character on a binary subspace can extend to many functions on the cube. Among extensions that respect the character under every subspace translation, the minimum possible exact tree size is two raised to the minimum Hamming weight of a character extension. Theorem 1 gives the exact best uniform approximation at every smaller leaf budget. The binary digit count in its formula charges the leaves spent covering inputs where the predictor has zero correlation. For minimum weight three, a four-leaf tree can agree on at most five eighths of inputs. Five leaves can reach three quarters.

Theorem 2 handles approximate symmetry. If a function is within error δ of an s-leaf tree and violates a random signed translation with probability η, put α = 1 − 2δ − 2η. For positive α, the required frequency coset contains a coefficient of magnitude at least α/s whose weight is at most floor(log₂(s/α)). A membership-query algorithm lists a witness in polynomial time given a positive lower bound on α. This extracts a sparse syndrome representative directly from certain proposed completions. It supplies neither a general learner nor hardness for learning.

Section 4 identifies a separate sufficient condition on the algorithmic side. Supplied with actual leaves of a common hidden tree covering all but ε mass, one can compile them in polynomial time. Discovering such leaves from queries is unresolved.

## Reproduce the checks

From this directory run the following commands with Python 3.10 or newer and Tectonic. The PDF is also buildable from the single LaTeX source with two standard LaTeX passes.

```sh
(cd code && python3 -B -m unittest -v test_coset_fourier frontier deferred_greedy test_orbit_learner test_overlap test_overlap_bounds test_address_mask test_nae_compilation test_diagonal_panels test_bicriteria_compiler test_grouped_address test_indexed_labels test_partition_penalty test_witness_colors test_priority_witness)
tectonic paper.tex
tectonic adaptive-greediness.tex
tectonic joint-queries.tex
tectonic address-mask.tex
tectonic fourier-compilation.tex
tectonic diagonal-projections.tex
tectonic cell-search.tex
```

The seven parity-extension tests include 56,326 positive-α cases across dimensions zero through three, every function, subspace character and nonredundant leaf budget there. A separate optimum-tree recurrence checks the frontier formula for all budgets through ten-bit parity and for every positive-minimum-weight affine coset through three variables, maximizing over all equivariant completions up to overall sign. Seeded oracle tests and exact estimator checks exercise the constructive algorithm. Its returned list contains every coefficient at the target threshold on the confidence event. It may also contain coefficients down to half that threshold.

[Lean 4.19 replay instructions](lean/README.md) cover the leaf extraction counting argument, capped-tree coverage and the popcount lower bound. The Fourier identities, probability estimates, extremal construction and learning problem are outside the machine proof.

## Literature and novelty

The [COLT open problem](https://arxiv.org/html/2206.14431) permits weakly proper output. The [almost-polynomial algorithm](https://arxiv.org/abs/2109.00637) returns a tree of at most the requested size. The [coding reduction](https://arxiv.org/html/2409.13096) uses random labeled examples under a constructed distribution. The [guarded example](average-depth.pdf) contradicts the mixed-depth size bound in [Theorem 1.1](https://arxiv.org/html/2605.12983v2). We found no full resolution in the primary literature reviewed. The paper cites prior parity cancellation and heavy Fourier search. The exact frontier and robust coset extraction statements have self-contained proofs. Priority for those formulations remains unestablished.

## Cite

```bibtex
@misc{AbdulHadi2026DecisionTreeParity,
  author       = {Nazeeh Abdul-Hadi},
  title        = {Small decision trees and parity extensions on the uniform cube},
  year         = {2026},
  howpublished = {Unrefereed preprint, GitHub repository nazeeh111/open-mathematics, commit a74b35411980e7a84a0ff5a30eed9ea5ec312ae7},
  url          = {https://github.com/nazeeh111/open-mathematics/tree/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/23-decision-tree-learning},
  note         = {Software Heritage: swh:1:dir:80a310581d91e5863cc0fde2f40a60b77d68d3a0;origin=https://github.com/nazeeh111/open-mathematics;anchor=swh:1:rev:bfb5c3c5485b08bee48c68d0f61a86b1cf41222d;path=/problems/23-decision-tree-learning/}
}
```
