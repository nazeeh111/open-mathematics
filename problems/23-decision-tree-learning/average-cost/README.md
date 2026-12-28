# Monotone decision trees and the average cost of subcube partitions

[Paper, 14 pages](partitions.pdf) · [LaTeX](partitions.tex) · [Source bundle](partitions.tar.gz) · [Lean proofs and checks](verification.md) · [Try all 64 inputs](https://nazeeh111.github.io/research/decision-tree-learning/#partition-cost)

**Can a partition cost less than a decision tree, even for an increasing rule?** Yes. This answers [Question 2.1 of Köhler-Schindler and Steif](https://research.chalmers.se/publication/551459/file/551459_Fulltext.pdf#page=11). Six fair bits suffice.

Imagine a card that records some of the input bits. Everyone whose input matches that card must get the same answer. A partition gives every input exactly one matching card. Its cost is the average number of recorded bits. A decision tree has to find its way to an answer by asking about one bit at a time. Its cost is the average number of questions.

| Best possible average on the same rule | Fair bits | Independent bits of mean $p$, with $z=p(1-p)$ |
| --- | ---: | ---: |
| Positions fixed by a partition | $33/8=4.125$ | $3+3z+6z^2$ |
| Questions asked by an exact tree | $67/16=4.1875$ | $3+3z+7z^2$ |
| Extra cost | $1/16$ | $z^2$ |

## Try the rule

Write the positions of the ones. Give the answer no if these positions fit inside any one of the ten triples below. Give yes otherwise. Turning on another bit can never change a yes into a no.

```text
123   124   135   146   156
236   245   256   345   346
```

For input `000011` only bits five and six are on. The card `–00011` leaves the first bit free. Both possibilities fit inside 156. The optimal tree described in the paper starts by reading positions one and two. After two zeros it reads both ones and then checks positions three and four. This particular tree spends six questions here. The proof in [Section 2](partitions.pdf#page=3) finds a loss for **every** choice of the first two positions, allowing the second to depend on the first answer. Other inputs can be cheaper for this tree than for this partition.

[Figure 1](partitions.pdf#page=4) shows the missing pair. [Theorem 1.1](partitions.pdf#page=2) proves the exact costs for every real $0<p<1$. [Lean 4](../barrier/lean/SixAcceptance.lean) checks both optimality statements and the strict inequality for all these biases.

## Can the small gap grow?

Yes. [Theorem 1.2](partitions.pdf#page=2) gives balanced increasing functions in infinitely many dimensions $n$. Even a randomized algorithm allowed to err on average with probability $1/3$ under uniform inputs must spend at least

$$
\frac{79}{399}\,n^{1/36000}
$$

times the optimal **exact** partition cost in expected queries. The exponent is small and positive. This is an existence proof. The intermediate function already uses $2^{384}$ input bits.

[Figure 2](partitions.pdf#page=8) shows how the construction works. A nearly unseen answer must stay hard to predict when an algorithm chooses when to stop looking. At the same time, the algorithm is free to interrupt one calculation, work on another and come back. Sections 3 and 4 handle these two issues separately. [The verification record](verification.md) distinguishes the analytic proof from the finite calculations.

## What this tells us about learning

A tree with $s$ leaves gives a partition of mean cost at most $\log_2 s$ on fair inputs. Reversing that argument with a constant loss in mean cost fails even if one third of the answers may be wrong. The [last section](partitions.pdf#page=13) gives a related separation for lists of disjoint subcubes covering almost all inputs.

The learning problem assumes the target has an actual small tree. These examples need large trees even at substantial error. They give no lower bound on learning time as a function of the promised tree size. For the constructive side, see [learning with hidden controls](../hidden-controls/).

[Reproduce the computations](verification.md) · [Return to the investigation](../)
