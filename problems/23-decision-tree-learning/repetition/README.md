# Learning decision trees with repeated variables

[Read the illustrated paper, 47 pages](repeat.pdf) · [Try all 32 ballots](https://nazeeh111.github.io/research/decision-tree-learning/repetition/) · [LaTeX](repeat.tex) · [arXiv source](repeat.tar.gz) · [Run the learners](code/) · [Lean and checks](verification.md)

**How can a tree get a vote wrong after seeing every ballot?** Five people vote. Three yes votes pass the proposal. The learner sees all 32 outcomes. It still has to decide which questions to keep.

[![Five-vote example. D decides two of the four ballots with prefix 100, which account for only two of the twelve ballots D can decide.](votes/ballots.svg)](https://nazeeh111.github.io/research/decision-tree-learning/repetition/)

We can count the same two ballots in two ways. **One half** of the ballots left after three votes depend on D. But only **one sixth** of D’s deciding ballots arrive here. Requiring one quarter removes that question. Requiring one eighth keeps it. The [four runs](code/check_ballots.txt) show how the best available tree changes.

## What the paper proves

An increasing Boolean rule has a hidden decision tree with at most $s$ leaves. Each variable appears at most $r$ times in the **entire tree**. Give the learner just those bounds, the input length $n$, an error tolerance $\varepsilon$, and examples drawn uniformly and labeled by the rule.

* **Output.** The learner writes an ordinary decision tree with at most $s$ leaves. With probability at least $2/3$, its error on a fresh uniform input is at most $\varepsilon$. The tree need not obey the same repetition bound.
* **Examples.** [Theorem 6.1](repeat.pdf#page=17) uses $O(s\log(2n+2)/\varepsilon)$ labels for any repetition bound. This matches the order of the upper bound obtained by enumerating the entire tree class. [Try the correction on two bits](code/votes.md).
* **Time.** Write $D=\lceil\log_2(16s/\varepsilon)\rceil$. [Corollary 1.2](repeat.pdf#page=3) gives polynomial time when $\varepsilon\ge D^{-c}$ and $\log_2 r\le CD/\log_2 D$ for fixed positive $c,C$. At fixed error this permits $r=s^{O(1/\log\log s)}$.
* **Queries.** [Theorem 1.1](repeat.pdf#page=2) also gives a deterministic increasing-target learner with at most $(n+1)s$ membership queries in the same time bound. Examples alone work for unate targets with unknown orientations. For an arbitrary Boolean target the randomized version takes a uniform input and all one-bit flips for each observation. It can schedule these queries in advance.

The distinction between **sample size and running time** matters. One may always supply $r=s$. On some increasing targets the two searches then explore superpolynomially many partial assignments. [Theorem 7.2 and Corollary 7.3](repeat.pdf#page=23) explain why. The polynomial-time question for every increasing target in [Blanc, Lange, Qiao and Tan, Section 4](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4) remains open.

## Three parts of the proof

1. **What can we throw away?** [Lemma 3.1](repeat.pdf#page=8) compares the original path with the questions still being asked. A question can lose influence after an earlier answer is dropped.
2. **How many histories survive?** [Theorem 4.2](repeat.pdf#page=11) counts lists of choices made while a set shrinks. The count works even when the shrinking sets are chosen after seeing the whole list. [See the four-set calculation](code/transport.md).
3. **Why can one batch serve many decisions?** [Section 6](repeat.pdf#page=17) corrects the previous tree on its mistakes. After $j$ skipped questions, at most $2^j$ different places can charge the same input for the next skip. This controls the sum of the errors without paying for every level separately.

For a different way to handle repetition, [Section 9](repeat.pdf#page=28) asks how many copies are compatible with one explanation of a changing edge. [Section 10](repeat.pdf#page=31) learns exactly by remembering failed comparisons.

## What is formally checked?

[Lean 4](../barrier/lean/Direct/RepeatLearn.lean) proves the success probability, error and leaf budget for the capped learner of Section 2 from independent uniform example tuples. It uses a larger sample size. The smaller sample bound in Section 6 and the asymptotic time analysis have written proofs. [Verification details and contributions](verification.md) · [Independent statements](../barrier/lean/RepeatAcceptance.lean) · [Literature review](../gate-rank/literature.md)

**Preprint** · Nazeeh Abdul-Hadi, *Learning decision trees with repeated variables* (2027). Developed with AI assistance. No peer review or submission is claimed.

[All decision tree results](../) · [Open Mathematics](../../../)
