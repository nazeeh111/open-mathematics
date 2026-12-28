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

## Reading the proof

| Start here | What to look for |
| --- | --- |
| [Pages 2–6](probes.pdf#page=2) | The model, the example with two probes, the assumptions and why adding cliques gives upper bounds. |
| [Pages 7–14](probes.pdf#page=7) | How choices of symbols encode a clique. The decoder narrows a long list to at most $q$ candidates, so one missing edge per candidate suffices. |
| [Pages 14–21](probes.pdf#page=14) | Why a solution gives a small tree. In the other direction a short leaf that misses a test would force too much error. |
| [Pages 21–24](probes.pdf#page=21) | The adaptive simulation, prediction cost, testing and SAT consequences. |
| [Pages 24–31](probes.pdf#page=24) | What changes when a prediction can read parities, or the output is a partition. |
| [Pages 31–35](probes.pdf#page=31) | How to remove all random choices from the construction. The four-record example is on page 33. |

The [worked example](code/) has a 124-leaf exact tree and a 65,100-leaf returned tree. Its eight-query transcript and uniform error can be checked without running the generator. It illustrates the output convention. The proofs establish the results for large instances.
