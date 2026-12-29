# One missing answer

[Short paper](erasure.pdf) · [LaTeX](erasure.tex) · [arXiv source bundle](erasure.tar.gz) · [Finite tests](code/erasure.py) · [Saved results](code/erasure.json) · [Lean statements](../barrier/lean/ErasureAcceptance.lean) · [Scope](verification.md)

You have a Boolean truth table with the answer at the all-zero input covered up. Each query shows you any other entry. You know the function depends on at most $q$ of the $N$ bits. You have no idea which bits they are. How many queries guarantee you can fill in the missing answer?

**The exact answer is $2q+1$ when $q<N$ and you can adapt your queries.** In particular, three unknown relevant bits among four give an answer of seven. If all the queries have to be chosen up front, ten are needed in that example.

## Try it with two relevant bits

First ask what happens on turning on bit 1 alone, bit 2 alone, then bit 3 alone. At least one of these three bits is irrelevant. Its answer is the missing value. You don't know which bit that is.

Suppose the three replies are **1, 0, 1**. Ask about turning on bits 1 and 2 together.

| Reply on the pair | What you can infer | What to do |
| --- | --- | --- |
| 0 | Adding bit 2 changed the answer from 1 to 0. Bit 2 matters. | Discard bit 2. The other two agree on 1, so return 1. |
| 1 | Adding bit 1 changed the answer from 0 to 1. Bit 1 matters. | Discard bit 1. Use the same comparison on bits 2 and 3. |

The rule is to discard the bit whose individual reply **matches** the pair. When two individual replies differ, this step always removes a relevant bit. Keep both copies of a repeated answer until a comparison eliminates one. At most two pair queries are needed in this example. The lower bound on [pages 4–5](erasure.pdf#page=4) allows guesses that turn on any number of bits at once.

## Two meanings of adaptive

There is a difference between letting the questioner choose the next query and letting the function choose its next input bit. When just one bit is guaranteed irrelevant, the first two columns below count the exact worst-case number of queries. The last column gives a lower bound when the function can select the next coordinate after seeing earlier bits.

| Input bits | Queries may adapt | Questions fixed up front | Function itself has depth at most $N-1$, questions may adapt |
| ---: | ---: | ---: | ---: |
| 4 | 7 | 10 | at least 7 |
| 6 | 11 | 21 | at least 20 |
| 10 | 19 | 55 | at least 143 |

The last column counts places where an alternative function can disagree with one fixed table, apart from the missing entry. Each alternative flips the missing answer and exactly one available answer. An exact procedure must visit every one of these places on the fixed table. The number grows exponentially. The [proof on pages 7–9](erasure.pdf#page=7) also gives a lower bound for a randomized procedure that may be wrong.

## Why this matters for decision trees

In [the reduction](README.md), an oracle looks up edges of a graph to answer one membership query. Imagine having small trees for every graph containing a clique with one vertex in each row. We would like to combine some of those trees to predict the label for a given graph $G$.

Add a clique in several different ways. Each insertion plays the role of one bit. Evaluate the trees for single insertions. When two answers disagree, evaluate the tree for both insertions together. If any of the inserted cliques missed all edges used by the rule on this input, the procedure gives the correct answer.

Write $h$ for the number of rows, with $h$ vertices per row. When the locations of up to $q$ probes are fixed by the input before reading any graph edges, $r$ independent random insertions all hit the probes with probability at most $(q/h^2)^r$. Averaging fixes the $r$ choices for the entire input distribution. If each tree used has at most $s$ leaves, the combined tree has at most $s^{2r-1}$ leaves.

Consequently a fixed positive error allows polynomial-size trees on **every** graph when $q$ stays below $h^2$ by a fixed fraction. This explains why a gap at high precision can coexist with small trees at constant error. The procedure assumes access to trees on other graphs. It does not teach the learner how to find them. The [limited adaptive extension](erasure.pdf#page=11) allows a small number of adaptive probes before and after one batch.

If the locations can keep changing with the replies, the [next paper](uniform.md) gives a different threshold. Its [address table](uniform.pdf#page=3) and [scan](uniform.pdf#page=12) show where the change comes from. [Try all three missing-bit paths](https://nazeeh111.github.io/research/decision-tree-learning/#one-missing-answer).

## Replay the tests

From this folder run

~~~sh
python3 -BO code/erasure.py
~~~

The script reconstructs the full [saved record](code/erasure.json) in memory using only the standard library. To regenerate the file, add the option `--write`. The following are separate checks.

* It enumerates every Boolean table through four bits. For each allowed number of relevant bits, it checks the elimination rule, computes a minimum fixed family and tests the opposite discard rule. With four bits and three allowed relevant bits, 472 of 942 tables defeat the reversed rule. An independent search over adaptive strategies runs through three bits.
* The adversary test explores all resulting transcripts through four bits, merging repeated states at the same length. In the four-bit, three-relevant-bit case it checks 17,782 states counted with length. Dropping the repeated marks from the lower-bound proof would fail in 252 of them.
* It checks the recursive strategies on every input through ten bits. Through six bits it independently optimizes the depth by trying every first coordinate. The latter comparison is finite. The paper needs only the displayed family of alternatives.
* On the two-row grid, consider four input bits. The first one, if present, identifies an edge. Return one precisely when it exists as an index and no other edge is present in the graph. The rule reads at most three edges. On the empty graph the function is OR. The script plugs the exact trees for graphs with an edge into the comparison procedure. The resulting written tree has 120 leaves, depth 10 and zero errors on all 16 inputs. It includes unreachable branches. The much smaller direct OR tree illustrates why the query lower bound applies only to a procedure that sees the other labels.
