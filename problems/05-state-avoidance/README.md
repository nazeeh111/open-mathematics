# 05 · Short words avoiding a prescribed state

**Partial result, 29 November 2026.** The proposed bound holds for every complete, strongly connected, synchronizing DFA having a letter of rank at most three. Rank means the number of distinct images of the letter. Independently, an exhaustive computation verifies the bound for every alphabet on at most five states. The [structural continuation](resume/) also proves the bound for one-cluster letters and further classes with unbounded minimum letter rank. The universal statement remains unresolved in this investigation.

## The question and its status

Write Q for the full n-state set. For a specified q, the word must send **every** starting state somewhere other than q. A different word may be used for each q. The proposed limit is 2n−2 for every n ≥ 2. Existence without the length limit follows by resetting, then moving the singleton if necessary. Strong connectivity supplies the move.

The original Conjecture 5 includes strong connectivity. Its Table 2 records exhaustive evidence with alphabet bounds that depend on n, including unrestricted alphabets for n ≤ 4 and up to eight letters at n = 5. Ferens, Szykuła and Vorel give the lower-bound family near 2n−2 and state the general quadratic upper bound (n−2)(n−1)+2. The 2026 survey still presents the linear bound as a conjecture, with different wording about connectivity. The original hypotheses govern this entry. Searches for the original conjecture, avoiding or avoidability thresholds, and recent results on avoiding and avoid-or-compress words found no resolution of this exact statement as of the date above. [Kisielewicz, Kowalski and Szykuła, §3 and Table 2](https://jakubkowalski.tech/Publications/Kisielewicz2016ExperimentsWith.pdf) · [Ferens, Szykuła and Vorel, MFCS 2021](https://doi.org/10.4230/LIPIcs.MFCS.2021.46) · [Szykuła, arXiv:2608.24245v2, §2.2](https://arxiv.org/html/2608.24245v2#S2.SS2)

## Results and verification

| Result | Evidence |
| --- | --- |
| The 2n−2 bound when a letter has rank at most three, for all n and alphabet sizes. A putative extremal pair forces every letter moving q to share a single exceptional state. The longest possible triple path then forces every letter to fix that state, contradicting strong connectivity. | [Complete argument, including the dimension lemma and short-word corollaries](rank-three.md) |
| For two through five states, any avoidable target from any initial subset can be avoided within 2n−2 letters. | [Exhaustive C++ checker, coverage argument, lower-bound control and replay counts](finite/) |
| Exact universal statement in Lean 4.19.0. Checked proofs for a rank-at-most-two letter, simultaneous avoidance from two states, the extremal pair structure used in the rank-three proof, and the exact distance eight of state 0 in the published five-state example. | [Formal statements, acceptance checks and axiom audit](lean/) |
| Structured searches near extremal binary automata, state splits and larger alphabets. A transposition construction raises the exact threshold by one on adding one state and gives essential ternary examples. | [Construction, generators, reported transition tables and independent verifier](search/) |
| Limits of stationary-mass descent, intersections of short images and the rank argument at minimum rank four. | [Derivations and explicit obstructions](approaches.md) |

The rank-three proof and the finite enumeration have separate checks. Lean covers the pair lemmas, while the triple argument has a mathematical proof and an independent source review. The finite-state claim depends on the C++ run. The [review record](review.md) identifies the evidence and scope for each check.

A remaining counterexample must have at least six states and minimum letter rank at least four, and must evade the short-word conditions in the rank-three note. For the rank-reduction approach, a larger theorem would need to control the cost after an early compression from four states to three. The present estimates allow that compression to leave a hard triple.

## Contributions and AI use

Nazeeh Abdul-Hadi developed the autonomous research framework used here, selected the exact conjecture, specified its three automaton hypotheses, and commissioned the status check, reproducible artifacts, independent checks and Lean verification. OpenAI Codex developed and drafted the restricted proof, implemented the searches and Lean proofs, and performed an independent-context mathematical review. The cited papers supply the original conjecture, the avoid-or-compress lemma and the binary extremal examples. This repository records partial research and makes no priority claim for the restricted results.
