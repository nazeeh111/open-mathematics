# How much of a graph does one membership answer need?

[Paper](probes.pdf) · [LaTeX](probes.tex) · [arXiv source bundle](probes.tar.gz) · [Worked example](code/) · [Verification and contributions](verification.md) · [Sources and priority](literature.md)

## The original question

A target is an unknown Boolean function with a decision tree of at most $s$ leaves. You can ask its value on any bit string, see the answer and decide what to ask next. Can you write an accurate decision tree in time polynomial in the number of bits $n$, the size bound $s$ and $1/\varepsilon$? Success means error at most $\varepsilon$ on uniformly random inputs with probability at least $2/3$. The output can have more than $s$ leaves.

**There is a conditional hardness result for exactly this model.** [Molei Wang, Theorem 1.1 and Appendix B](https://github.com/Lixiaoyiao/learning-theory-lean/blob/cb1a551860214020d9894b7d89ecf31aeef668ca/papers/09_cost_of_returning_decision_tree.pdf) gave it for [Blanc, Lange, Qiao and Tan's Open Problem 1](https://proceedings.mlr.press/v178/open-problem-blanc22a.html). See the [independent audit](../prior/).

The assumption concerns Grid Clique. In an $h$ by $h$ grid of vertices, choose one vertex in each row so that all chosen vertices are connected to one another. You may use a column more than once. The hypothesis rules out one-sided randomized time $2^{o(h\log h)}$. A polynomial learner would give a much faster search, in $2^{O(h)}$ time. You can check the proposed clique directly, so a false solution is never accepted. The assumption is unproved. An unconditional answer remains open in the sources checked.

## What this paper adds

Imagine simulating the learner. It sees a Boolean oracle. Behind the oracle sits a graph. **The number $q$ counts graph edges read to answer one query.** It does not limit how many queries the learner may ask or how it may adapt them.

Consider a rule that flips a public input bit if a condition on the other input bits holds and up to $q$ specified graph edges are all absent. Their locations are fixed by the input before inspecting the graph. Suppose graphs with a solution always give trees of depth at most $D$. Write $s=2^D$.

* **With two probes** the construction can make even $s^{3(1-\delta)}$ leaves insufficient on graphs without a solution, for any small fixed $\delta>0$ at the stated accuracy. There is always an exact tree with at most $2(s/2)^3$ leaves. The leading exponent three is sharp.
* **With $q$ probes** the corresponding leading exponent is $q+1$. The paper constructs these gaps deterministically for $1\le q\le h^\rho$ for every fixed $0<\rho<1/2$. The proof recovers a clique from any sufficiently accurate explicit tree within the size limit.
* **With arbitrary adaptive edge access per answer** there is a different sharp threshold. If $q<h^2$, depth on every graph is bounded in terms of $h,q,D$ alone. At $q=h^2$, the target can read just one input bit on every graph with a solution and require arbitrarily many on the empty graph.

The first two claims have a precise accuracy requirement. Given fixed $0<\delta\le 1/2$ and $0<\lambda<1-2\rho$, the construction gives $D=\Theta(h)$ and $w=O(\sqrt{hq}+q^2h^\lambda)=o(h)$. A tree with at most $2^{(1-\delta)(q+1)D}$ leaves and error at most $2^{-w}$ yields a solution. For fixed $q$ one can take $w=O(\sqrt h)$. The construction is asymptotic and uses large constants.

### Why a larger output still gives a barrier

Pad with unused fair bits so $n=s=2^D$. Set $\varepsilon=1/n$, which is small enough for recovery. Every polynomial running time now bounds the number of leaves written by $s^C$ for some fixed $C$. Choose a **constant** $q$ with $(1-\delta)(q+1)>C$. This is the point where the allowed output size enters the argument. No promise on the learner is used on graphs without a solution. The simulation enforces its time limit on every run.

Taking $q$ of order $\log h$ also handles effective running times $2^{o(D\log D)}$. The paper treats predictors that probe bits or parities after training, arbitrary overlaps in DNF and CNF outputs, and a version that looks up clauses of a 3-CNF directly.

### What limits the result

For any rule that reads at most $q$ edges per answer, plant a clique by choosing a uniform vertex independently in each row. Each edge in the original query transcript has probability at most $1/h^2$ of being added. Averaging shows that some repaired graph agrees with the original labels except on a fraction at most $q/h^2$ of inputs. When $q=o(h^2)$, its small exact tree already approximates the original graph at any fixed positive error for sufficiently large $h$. This is a limit on this style of reduction. Wang's fixed-error implication uses a separate approximation hypothesis.

The [companion paper](erasure.pdf) gives a stronger limit when edge locations are chosen before probing. For any fixed positive error and any fixed $0<\delta<1$, every graph admits a polynomial-size approximating tree if $q\le(1-\delta)h^2$ and all graphs with solutions have small exact trees. Its key step solves a simple puzzle. An unknown Boolean function depends on at most $q$ of $N>q$ bits. To recover a single hidden entry from the other entries, exactly $2q+1$ adaptive queries suffice and are sometimes necessary. [Try it with three bits](erasure.md) · [LaTeX](erasure.tex) · [Source bundle](erasure.tar.gz)

### When the oracle chooses its edges one at a time

[The next paper](uniform.pdf) proves different bounds at fixed error when each edge can be chosen after reading the last reply. Write $N=h^2$. For every fixed $0<\delta<1/2$ the following hold.

* At most $(1/2-\delta)N$ probes force a polynomial-size approximating tree on every graph if all graphs with solutions have small exact trees.
* At $\lfloor N/2\rfloor$, [Theorem 8.1](uniform.pdf#page=20) gives at most $2N$ leaves on all graphs with a solution and a superpolynomial lower bound on the empty graph. This holds at every fixed error strictly between zero and one half. [Lean theorem](../barrier/lean/ThresholdAcceptance.lean)
* At $(1/2+\delta)N$ probes a different rule has linear-size trees on graphs with solutions and an exponential lower bound at one-third error on the empty graph.

The halfway example also works when the budget fraction tends to one half from below, along a sequence of growing dimensions. These are comparisons of tree sizes. The hard case in the examples is easy to recognize.

For a depth comparison the paper uses a table with sixteen addresses. A certificate fixes four bits. Finding the answer costs 4½ reads on average. Repeating the table magnifies the gap. [Visual guide](uniform.md) · [LaTeX](uniform.tex) · [Source bundle](uniform.tar.gz)

## Reading the proof

| Start here | What to look for |
| --- | --- |
| [Pages 2–7](probes.pdf#page=2) | Why a larger output is allowed. Figure 1 shows three ways to add a clique when there are only two probes. |
| [Pages 8–9](probes.pdf#page=8) | The two directions of the reduction and a table of the parameters. |
| [Pages 9–16](probes.pdf#page=9) | How symbols encode a clique. The decoder reduces a long list to at most $q$ candidates. Figure 3 combines a missing edge from each into one test. |
| [Pages 17–23](probes.pdf#page=17) | Why a solution gives a small tree. Figure 4 counts how many inputs can lead to the same error. |
| [Pages 24–27](probes.pdf#page=24) | The adaptive interaction, prediction cost, testing and SAT consequences. |
| [Pages 27–34](probes.pdf#page=27) | What changes when a tree can read parities or the output is a partition. Figure 5 works through a four-bit example. |
| [Pages 34–39](probes.pdf#page=34) | How to remove all random choices. The four-record example is on page 37. |

The [worked example](code/) has a 124-leaf exact tree and a 65,100-leaf returned tree. Its eight-query transcript and uniform error can be checked without running the generator. It illustrates the output convention. The proofs establish the results for large instances.
