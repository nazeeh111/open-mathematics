# Exact order-four replay

The maximum is 10 when there are four men and four women with complete strict rankings. This is the previously known order-four result of Eilers, as reported in Thurber. It verifies the case $k=2$ of the power-of-two equality. [Thurber, 2002](https://doi.org/10.1016/S0012-365X(01)00194-7)

Take a maximal chain from the men-optimal matching to the women-optimal matching in any profile and relabel the women so that the chain starts at the identity. Each step cyclically exchanges the partners of a set of men. Once a man leaves a partner he never returns to her. Consequently every chain occurs among the finite histories enumerated here. Each step creates at least two previously unseen pairs and only twelve pairs are initially unseen.

Normalization puts each man's successive partners at the beginning of his list in chronological order and each woman's successive partners first in reverse order. Moving the other partners to the bottom preserves every original stable matching, and only encountered partners are stable partners in the normalized profile. The order of the unused tail in a list is immaterial: encountered pairs dominate all others, and Lemma 2.4 gives the same stable partner set for every such completion. The enumeration uses increasing numerical order for each tail. In the normalized profile the rotation poset is the transitive closure of the earlier-to-later constraints on steps sharing a man. Its ideals count its stable matchings. [Ghorbani and Mnich, Propositions 2.3, 2.5 and 3.5 and Lemmas 2.4 and 3.2](https://arxiv.org/html/2611.06494v1)

Run `python3 size-four.py` from this folder. From each matching the script tests all 24 possible successors for a single cycle and excludes revisited pairs. It processes every prefix so that an original maximal chain may end before the search runs out of allowed moves. For every history, it compares the ideal count with an independent blocking-pair test on every permutation of the reconstructed complete profile. Both counts agreed in all 1,859 histories.

| Stable matchings | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Histories | 1 | 20 | 182 | 588 | 480 | 300 | 120 | 120 | 0 | 48 |

The following attaining profile uses labels 0 through 3 with the best partner first.

| Agent | Man's ranking | Woman's ranking |
|---:|---|---|
| 0 | 0 1 3 2 | 2 3 1 0 |
| 1 | 1 0 2 3 | 3 2 0 1 |
| 2 | 2 3 1 0 | 0 1 3 2 |
| 3 | 3 2 0 1 | 1 0 2 3 |

Writing each matching as the four men's partners in order, the blocking-pair test accepts precisely `0123`, `0132`, `1023`, `1032`, `1230`, `2301`, `2310`, `3012`, `3201` and `3210`. Together the coverage argument and this profile establish both inequalities for $M(4)=10$.
