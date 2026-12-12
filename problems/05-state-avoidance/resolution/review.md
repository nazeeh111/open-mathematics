# Review and provenance

The exact target was checked in the original Conjecture 5 and against the November 18, 2026 avoiding-words survey revision. Targeted searches for an earlier counterexample, a superlinear single-state avoiding threshold, and an Ω(n log n) lower bound in the strongly connected synchronizing class found no earlier resolution on November 29, 2026. Ferens, Szykuła and Vorel's superlinear results for other subset sizes do not establish this singleton result. [Original paper](https://arxiv.org/abs/1607.04025) · [2021 lower bounds](https://doi.org/10.4230/LIPIcs.MFCS.2021.46) · [2026 survey](https://arxiv.org/html/2608.24245v2#S2.SS2)

The construction originated in an attempt to simulate an infrequent gate using clocks shared by several states. A probabilistic precursor used independent queries of a random tape. The final construction instead uses doubling modulo a multiple of 16. The low bits select a surviving trajectory on an interval of starts with a common history. All transitions are explicit.

Internal reviews checked the guard invariant, cost of reading the interval, synchronization, piecewise affine updates, stability of the chosen bits under modular reduction and carries, and the infinite family. A separate implementation builds the full transition rows and uses a different reset construction. Independent clean Lean replays verified the exact disproof. Local review packet `0fd397a11bbacb45e8b3a2226922241e7029d6fb5baa51533f5b94eb27cb0233` froze the manuscript, final theorem, acceptance file and checker report. Review corrected the bibliographic venue of the 2016 paper and the entry index now reflects the resolution. The complete source dependency closure for replay is included in the repository.

This is an unrefereed preprint.

Packet `caf1418858563b38b73c83d89a0008d550187cf5506e014744651398b541fca2` pins the corrected paper, PDF, checker and the full Lean source closure, including the upstream definition and independent acceptance module. Stack+ verified the snapshot against the files.

Final packet `c51279ea724f4c78c92184a2181e25207bdc5eace8b747ae96638bdf44b80ad0` also includes the upper bound 73,740 from the reset word followed by one gate. The compiled four-page PDF was rendered and inspected.
