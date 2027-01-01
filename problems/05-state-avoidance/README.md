# 05 · State avoidance in binary synchronizing automata

A machine has two commands, written as letters. How long must a word be to guarantee that the machine finishes outside a chosen state, no matter where it starts?

**For every $n\ge257$, some $n$-state machine needs at least $n^{3/2}/1024$ letters.** The machine has a transition for both letters at every state. Every state can reach every other, and a single word can bring all states to the same place. Lean 4 verifies these properties and the lower bound for every possible word.

**[Read the four-page paper](exponent/ramp/paper.pdf) · [Inspect the Lean statement](exponent/ramp/Acceptance.lean) · [Run the example](#try-the-million-state-example) · [Check the proof](#verify-the-results)**

## Try the million-state example

The construction on **1,000,001 states** has a target whose shortest avoiding word has length between **15,562,500 and 15,812,502**. The interval theorem gives the lower endpoint. An explicit word attains the upper endpoint. The exact minimum for this instance is unknown here.

From this directory, run the [standalone example](exponent/ramp/million.py) with Python 3.10 or later.

```sh
python3 -IB exponent/ramp/million.py
```

The program constructs the gate, starts with every state and evaluates repeated blocks by squaring. It leaves 63,755 distinct outputs. None is the target, state 0.

## What the exponent means

Write $d(q)$ for the shortest length avoiding state $q$, and $A_2(n)$ for the maximum of $d(q)$ over the binary machines above and their targets. The [interval construction](exponent/ramp/) gives one target at each order $n\ge257$ with

$$
\left|d(q)-\frac{n^{3/2}}{64}\right|\le n.
$$

Consequently $\liminf_{n\to\infty} A_2(n)/n^{3/2}\ge1/64$. The coefficient $1/64$ describes this family. A [second parameter choice](exponent/ramp/Density.lean) gives the same order of growth as a lower bound for any prescribed fraction below one of the targets in a single table.

**The unrestricted exponent remains open.** For $n\ge257$ the bounds are

$$
\max\left\{\frac{n^{3/2}}{1024},\,\frac{n^{3/2}}{64}-n\right\}
\le A_2(n)\le \frac{n(n+1)}{2}-2.
$$

See [the remaining obstacle](exponent/#what-would-change-the-answer) for the distinction between this family and the maximum.

The interval construction removes the square-root logarithmic loss in [Xinping Su’s construction](https://doi.org/10.5281/zenodo.25666048). The [two-cycle upper bound](exponent/) gives $O(n^{3/2})$ when one letter has exactly two directed cycles, even with trees leading into them. [Su’s general upper bound](https://doi.org/10.5281/zenodo.25337336) is quadratic.

## How the interval works

One letter advances two rings. The other acts as a gate, sending states to a chain, a guard or a smaller circle of positions called anchors. To lose the first chain state, the machine needs a gap in the occupied anchors. A short run just rotates them. Each sufficiently long run followed by a gate can increase the longest gap by at most one while the invariant applies. This is why the [proof excluding shorter words](exponent/ramp/Lower.lean) needs both the number and the cost of the long runs.

For 577 states take $p=3$ and a chain of length $L=43$. With gate $a$ and clock $b$, the witness is $a(b^{72}a)^3b^{105}a$. Start with the final 106 letters and ask which positions after the first gate can still reach the target. Prepending a 73-letter block removes exactly the rightmost remaining predecessor. The diagram shows seven nearby anchors.

![At suffix lengths 106, 179, 252 and 325, the predecessor sets are {27,28,29}, {27,28}, {27} and the empty set.](exponent/ramp/predecessors.svg)

With the [initial gate](exponent/ramp/Witness.lean), the full word has 326 letters. The empty final row proves that it avoids the target from all 577 starting states.

## Why the last letters matter

On [one machine with two possible suffixes](exponent/relay/), start with the image after one gate. Count how many of these states reach the target through the suffix. Prepend blocks that map this image back into itself. With one suffix, any sequence of such blocks that strictly reduces the count to zero must include a block of at least **16,274,916 letters**. With a different suffix on the same machine, **15,554 letters suffice for the entire word**. Both statements concern the same target on 1,105,520 states.

The gap occurs in an infinite family. The [proof](exponent/relay/#what-forces-the-long-block) explains why allowing an algorithm to choose its suffix changes the question.

## Can every step reduce the count?

**The proposed rate fails even with a free choice of both ends.** The [three-ring construction](exponent/cascade/) rules out blocks of linear length that always remove at least $\lceil c k^2/n\rceil$ of the $k$ remaining predecessors, for any fixed $c>0$. Prefixes and suffixes can be chosen after seeing the table. The initial words have a linear budget, and the images can change subject to the return condition.

When a predecessor disappears on one ring, an interval of predecessors can take its place on another. The [proof counts their contributions across many cuts](exponent/cascade/#counting-intervals-across-cuts). On 786,433 states the explicit avoiding word lets the count rise from **8 to 60** before clearing it. The obstruction concerns the decreasing strategy. The same family admits avoiding words of length $O(n^{4/3}\log n)$.

## How many starts can still matter?

Pick a prefix and look at its image. During the rest of the word, two visits to the target need different starting states if the letters between the visits do not bring the target back to itself. If enough such visits are required, some prefix must miss the target.

The [four-page note on counting returns](exponent/returns/returns.pdf) gives an infinite family where the cheapest proof using this count against the full prefix image costs $\Theta(n^2/\log n)$ letters. Actual avoidance takes $\Theta(n^{3/2})$. Extra states keep the image large while the avoiding word leaves them alone. The [proof](exponent/returns/) identifies the states that account for this extra cost.

## Verify the results

From this directory, use Lean 4.19.0 and Python 3.10 or later. All five builds use the [original definitions](lean/StateAvoidance.lean). The example and the finite checks need only the Python standard library.

```sh
sh exponent/ramp/replay.sh
sh exponent/lean/replay.sh
sh exponent/relay/replay.sh
sh exponent/cascade/replay.sh
sh exponent/returns/replay.sh
```

The first command rebuilds the [construction](exponent/ramp/EveryOrder.lean), compares [nine axiom reports](exponent/ramp/axioms.txt) and checks the [finite certificates](exponent/ramp/certificates.json), including 1,497,928 interval cases. The second checks the [upper-bound and alphabet-reduction results](exponent/#reproducible-checks). That guide distinguishes the conditional Lean statements from the arguments on paper.

The third checks the [two suffixes](exponent/relay/) and replays the [numerical examples](exponent/relay/certificates.json). The fourth verifies the [finite count across cuts](exponent/cascade/Cuts.lean) and [rebuilds both rows](exponent/cascade/check.py) at five orders. The [window estimates](exponent/cascade/#the-two-window-properties) used by that count have written proofs. The fifth checks the [incompatible cuts and conditional cost bound](exponent/returns/#replay) and rebuilds the binary examples.

## The original counterexample

The conjectured limit was $2n-2$. On 20,481 states this gives 40,960. The [original Lean certificate](resolution/) proves that 43,531 letters are necessary and verifies the negation of Conjecture 5 of [Kisielewicz, Kowalski and Szykuła](https://arxiv.org/abs/1607.04025), also posed in [Szykuła’s survey](https://arxiv.org/abs/2608.24245v2). [Ferens, Szykuła and Vorel](https://doi.org/10.4230/LIPIcs.MFCS.2021.46) previously gave examples requiring $2n-3$.

[Original paper](paper.pdf) · [Source](paper.tex) · [Transition table](resolution/dfa.json.gz) · [Pinned version](https://github.com/nazeeh111/open-mathematics/tree/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/05-state-avoidance) · [Portfolio](https://nazeeh111.github.io/research/state-avoidance/)

## Follow-up · 14 December 2026

A [separate exhaustive calculation](minimum/) found **210 shortest words of length 45,863** for that table. Run `python3 -IB minimum/word.py` to replay one. It ends in seven possible states, all different from 0.

The [follow-up preprint](minimum/avoidance.pdf) gives a written construction at every sufficiently large order with distance asymptotic to $\tfrac14 n\log_2 n$. It gives a 4,033-state counterexample by proof and a 2,305-state example by finite computation.

## Why short words fail

In the original 20,481-state table, entering the costly interval after the first gate requires at least 8,706 letters. With four or fewer such blocks, bit selection supplies an initial trajectory to the target whenever the guard cannot. This forces at least $1+5\cdot8{,}706=43{,}531$ letters. The [review record](resolution/review.md) covers that argument and the earlier literature.

## Earlier research

The earlier results remain valid on their stated domains. The [rank-three proof](rank-three.md), [arbitrary-alphabet finite search](finite/), [extremal examples](search/), [first bottlenecks](approaches.md), [original Lean modules](lean/), and [structural continuation](resume/) document those results. The [construction notebooks](third/) record the transfer, clock models and tests that led to the counterexample.

## Cite

For the three-halves lower bound, cite [*An interval construction for avoiding a state in binary automata*](exponent/ramp/paper.pdf), 30 December 2026, [archived source and certificates at commit `04d94ed`](https://github.com/nazeeh111/open-mathematics/tree/04d94ed1543e1289b840258b2c58d2841603943e/problems/05-state-avoidance/exponent/ramp). This is an unrefereed research result. Nazeeh Abdul-Hadi directed the investigation. OpenAI Codex assisted with the construction, proofs and verification.

The original counterexample has a separate citation.

```bibtex
@misc{AbdulHadi2026StateAvoidance,
  author       = {Nazeeh Abdul-Hadi},
  title        = {Superlinear state avoidance in binary synchronizing automata},
  year         = {2026},
  howpublished = {Unrefereed preprint, GitHub repository nazeeh111/open-mathematics, commit a74b35411980e7a84a0ff5a30eed9ea5ec312ae7},
  url          = {https://github.com/nazeeh111/open-mathematics/tree/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/05-state-avoidance},
  note         = {Software Heritage: swh:1:dir:adbbee710c12833d91173474205cdc3e9565190c;origin=https://github.com/nazeeh111/open-mathematics;anchor=swh:1:rev:bfb5c3c5485b08bee48c68d0f61a86b1cf41222d;path=/problems/05-state-avoidance/}
}
```
