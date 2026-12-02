# Review and replay of the word-game result

The ORdős repository's [record for Problem 58](https://github.com/ordos-problems/ordos-problems.github.io/blob/main/api/problems/kunit-prophet-iid-monotonicity-in-T.json) again reported open status and zero submissions on 2 December 2026. This companion records partial progress and makes no priority claim.

A separate Codex reviewer checked the ordered-cut equivalence, the arrival-edge convention in the rectangular recursion, and the calibrated dual including its finite-support reduction. The reviewer checked the word/cut identity on 17,560 path pairs and the insertion identity on 8,745 pairs, replayed the five-to-four transfer for all 240 comparator intervals, the three two-sided value certificates, and the seven-to-six obstruction. The reviewer also checked that the tangents at the endpoints imply the claimed bounds on each entire interval. A second calculation certified the seven-draw lower witness with Bernstein subdivision over every comparator, independently of the Sturm separator. These are internal AI checks. External mathematical review remains outstanding.

The initial review packet is `2288f5feb0ef041c03666d6f5a5c89ca578ad109d57c5c9f20a832624f26dccd`. The final child packet is `183ec42f0883c02c96ecf7a3fe54901f046dd41775118b67d1334a2945470db1`. Run `stack+ review verify ID --current` for the child from the containing Problem 22 folder. It pins the reviewed manuscript, reduction, dual and certificate data.

Run from this directory with standard Python 3 and assertions enabled:

~~~sh
python3 separation.py
python3 five-to-four/verify.py
python3 six-and-seven/verify.py
python3 seven-to-six/verify.py
tectonic word-game.tex
~~~

The [Lean project](lean/README.md) proves that a local Bellman potential equation and finite flow conservation imply the global sum identity at every capacity and horizon. Both theorems compiled with Lean 4.19.0 and Mathlib v4.19.0. Their dependencies are `propext`, `Classical.choice` and `Quot.sound`. The derivation of the local Bellman equation from the stochastic model, the order constraints, the layer integral, and the numerical word-game certificates retain written or rational computational proofs.

The two-choice comparisons are certified from two through seven draws. Uniform deletion preserves every word distribution's guarantee from five draws to four and fails to do so from seven to six. The latter pair of optimized values still has the conjectured order. For general horizons the calibrated dual identifies the missing step as a comparison of the added online cost and the added prophet benchmark along near-minimizing adversaries. The prefix-insertion construction preserves the mean equations. Its objective comparison remains unproved.
