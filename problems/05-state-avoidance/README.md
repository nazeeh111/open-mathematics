# 05 · Superlinear state avoidance in binary synchronizing automata

**Disproved, November 29, 2026.** A complete, strongly connected, synchronizing binary automaton on **20,481 states** has a designated state that requires an avoiding word of length **at least 43,531**. Kisielewicz, Kowalski and Szykuła's Conjecture 5 gives a limit of **40,960** on this automaton. Lean 4.19.0 verifies the exact negation of the conjecture.

**[Paper PDF](paper.pdf) · [LaTeX source](paper.tex) · [Explicit transition table](resolution/dfa.json.gz) · [Lean proof and replay](resolution/) · [Portfolio entry](https://nazeeh111.github.io/research/state-avoidance/)**

Nazeeh Abdul-Hadi developed the research framework, selected the exact conjecture, directed the investigation and specified the requirements for independent and formal verification. OpenAI Codex developed the construction and arguments, implemented the checks and drafted the manuscript.

## Why short words fail

One letter rotates two cycles. The other reads a small interval near the end of one cycle. Entering that interval from the states left by a previous gate costs at least 8,706 letters. As long as at most four such blocks have occurred, a bit-selection argument produces an initial trajectory ending at the target whenever the guard alone cannot supply it. Thus every avoiding word costs at least one initial gate and five of these blocks. The transition rule also gives directed paths between every pair of states and a reset word.

The same construction with a variable bit index gives avoidance distance Ω(n log n) for infinitely many state counts. That statement has a written proof. The concrete 43,531 lower bound, strong connectivity, synchronization and exact conjecture negation are checked by the Lean kernel without admissions or problem-specific axioms. An explicit word avoids the displayed target in 73,740 letters. Its exact shortest length and the smallest counterexample remain undetermined here. [Proof and independent checks](resolution/) · [Literature and review record](resolution/review.md)

## Earlier research

The earlier results remain valid on their stated domains. The [rank-three proof](rank-three.md), [arbitrary-alphabet finite search](finite/), [extremal examples](search/), [first bottlenecks](approaches.md), [original Lean modules](lean/), and [structural continuation](resume/) document those results. The [construction notebooks](third/) record the transfer, clock models and tests that led to the counterexample.
