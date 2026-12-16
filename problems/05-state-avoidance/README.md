# 05 · Superlinear state avoidance in binary synchronizing automata

> **Status for citation (2026-12-16).** A 20,481-state binary synchronizing automaton refutes Conjecture 5 of Kisielewicz, Kowalski and Szykuła (arXiv:1607.04025), which is Conjecture 2 of Szykuła's 2026 survey. The conjecture says every state of a synchronizing automaton on n states has an avoiding word of length at most 2n−2. This refutation is Lean-verified (theorem conjectureFalse), and so is the lower bound of 43,531 letters for the shortest avoiding word of the target state (avoidanceLowerBound), against 2n−2 = 40,960. We have high confidence in this. The same unrefereed preprint gives a written proof, not machine-checked, that an explicit infinite family has single-state avoidance distance Ω(n log n) along its state counts; Frontier checked that written proof and found no gap, with fairly high confidence. The earlier lower bound of 2n−3 is due to Ferens, Szykuła and Vorel (MFCS 2021).
>
> Pinned commit: [`a74b354`](https://github.com/nazeeh111/open-mathematics/tree/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/05-state-avoidance) · Paper: [paper.pdf](paper.pdf) (blob `7be749a`) · [Lean proof and replay](resolution/) · [How to cite](#cite)


**Disproved, November 29, 2026.** A complete, strongly connected, synchronizing binary automaton on **20,481 states** has a designated state that requires an avoiding word of length **at least 43,531**. Kisielewicz, Kowalski and Szykuła's Conjecture 5 gives a limit of **40,960** on this automaton. Lean 4.19.0 verifies the exact negation of the conjecture.

**[Paper PDF](paper.pdf) · [LaTeX source](paper.tex) · [Explicit transition table](resolution/dfa.json.gz) · [Lean proof and replay](resolution/) · [Portfolio entry](https://nazeeh111.github.io/research/state-avoidance/)**

## Follow-up · 14 December 2026

The author's exhaustive search reports that the shortest word avoiding the target state of the original table has length 45,863, with [210 shortest words](minimum/shortest.txt); this exact minimum is not independently verified, and Lean proves only the lower bound 43,531. Try one from this directory with Python 3.10 or later.

```sh
python3 -IB minimum/word.py
```

The example ends in seven states and none is 0. The [replay guide](minimum/) includes a one-letter change that fails from state 32 and two separate implementations of the finite search.

The [new preprint](minimum/avoidance.pdf) constructs strongly connected synchronizing binary automata at every sufficiently large order. The distance divided by *n* log₂ *n* tends to 1/4. A written proof gives a 4,033-state counterexample. A finite check gives one on 2,305 states. The new results and the original Lean certificate have distinct scopes.

## Why short words fail

One letter rotates two cycles. The other reads a small interval near the end of one cycle. Entering that interval from the states left by a previous gate costs at least 8,706 letters. As long as at most four such blocks have occurred, a bit-selection argument produces an initial trajectory ending at the target whenever the guard alone cannot supply it. Thus every avoiding word costs at least one initial gate and five of these blocks. The transition rule also gives directed paths between every pair of states and a reset word.

The same construction with a variable bit index gives avoidance distance Ω(n log n) for infinitely many state counts. That statement has a written proof. The concrete 43,531 lower bound, strong connectivity, synchronization and exact conjecture negation are checked by the Lean kernel without admissions or problem-specific axioms. The November paper gave an explicit word of length 73,740. The follow-up determines the exact minimum on this table. Finding the smallest counterexample remains a separate question. [Proof and independent checks](resolution/) · [Literature and review record](resolution/review.md)

## Earlier research

The earlier results remain valid on their stated domains. The [rank-three proof](rank-three.md), [arbitrary-alphabet finite search](finite/), [extremal examples](search/), [first bottlenecks](approaches.md), [original Lean modules](lean/), and [structural continuation](resume/) document those results. The [construction notebooks](third/) record the transfer, clock models and tests that led to the counterexample.

## Cite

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
