# One certificate for many polynomial signs and a learner for monotone decision trees

[Paper, 26 pages](lists.pdf) · [Try the two examples](https://nazeeh111.github.io/research/decision-tree-learning/test-lists/) · [LaTeX](lists.tex) · [Source bundle](lists.tar.gz) · [Run the learner](code/API.md) · [Verification](verification.md)

**Two signs can change together.** Start at 000 and try flipping any pair of bits in [Figure 1](lists.pdf#page=2). Each pair changes at least one answer. The last pair reverses both, leaving the product positive. Watching only the product misses that change.

How much weight do we need to put on the bits so that every change of an answer costs at least one? Half a unit on each bit works. No lighter assignment works. Adding up the three pair requirements counts each bit twice, so the total must be at least $3/2$. Protecting just the product sign costs one.

## What holds for any list of tests?

Take $t$ real polynomials of degree at most $d$ and record which ones are positive. We can fix any subset of the bits and ask the same question on the inputs that remain. This smaller cube is a **face**.

[Theorem 1.1](lists.pdf#page=2) gives a point on every face where the total weight needed is at most $c_d t^{d+2}$. The constant depends only on the degree. The bound covers changes involving any number of bits. If the tests never take the value zero, **every** point maximizing the absolute product works. Otherwise shift each threshold slightly while preserving its answers, then maximize. For tests depending only on the number of ones, [Section 4](lists.pdf#page=8) gives a sharp limiting bound.

This answers the fixed-list question at the end of [Fractional certificates for polynomial tests](../gate-rank/transcripts.pdf). The number of distinct tests available to an adaptive procedure can be much larger than the number it runs on a given input.

## How does this help a learner?

In [Figure 6](lists.pdf#page=12) there are four pairs of switches. The lamp needs one complete pair and at least one other switch on. Suppose $a,b,c$ are on. The lamp is lit. If instead $a,d,f,h$ are off, it must be dark. These two explanations disagree at just one switch, $a$.

Keep the second explanation fixed. In the first one, $e$ or $g$ can replace $c$. Only $a$ and $b$ are compulsory. The learner can use that smaller set to group several explanations together. The smaller set alone need not turn the lamp on.

[Theorem 5.3](lists.pdf#page=13) permits six ways to group such pairs of explanations. At each stage the learner can set some pairs aside, ask about a bit that occurs often among the others, and remember what it set aside. The cost depends on the number of distinct unions built from a group. Repeated choices can be paid for together. The learner needs neither a complete list of explanations nor the hidden polynomials.

| Result | Guarantee |
| --- | --- |
| [Fixed tests with extra bits](lists.pdf#page=3) | Polynomial time for fixed $d,t$ and logarithmic cost for extra bits. The number of extra bits can be large. |
| [Different exceptions at each step](lists.pdf#page=13) | At most $(n+1)s$ membership calls and time $2^{O(K)}(2s)^{O(B)}\operatorname{poly}(n+1,1/\varepsilon)$ under Definition 5.2. The learner finds its own parameters. |
| [Limit of the method](lists.pdf#page=23) | A short tree selects among majorities. It has an efficient learner by a [different argument](../hidden-address/), but the six choices above cannot give the desired parameter bounds. |

The target is increasing and has an exact tree of at most $s$ leaves. The output is an ordinary tree of uniform error at most $\varepsilon$ and may have more leaves. On the eight switches the reference run used 234 calls and gave a 66-leaf tree correct on all 256 inputs. The optimum has 49 leaves.

**[BLQT Section 4](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4) remains open in this investigation.** The missing step is polynomial total time from the leaf bound alone. A small number of oracle calls does not control the work between calls.

[Back to decision tree learning](../) · [Sources and comparison](../gate-rank/literature.md)
