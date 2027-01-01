# What counting returns can prove about state avoidance

On one infinite family, the shortest word avoiding a specified state has length $\Theta(n^{3/2})$. Even the cheapest certificate based on counting incompatible visits against the full prefix image costs $\Theta(n^2/\log n)$. The automata are complete, binary, strongly connected and synchronizing.

[Four-page note](returns.pdf) · [LaTeX](returns.tex) · [Lean proofs](Returns.lean) · [Finite checks](check.py)

## The test

Choose a prefix $p$. Only the states in its image $Qp$ can supply visits to $q$ during the remaining word $v$. A cut is a position before, between or after letters of $v$. Two cuts are incompatible if starting from $q$ at the first cut would miss $q$ at the second. They must use different starting states.

Let $W(v)$ be the largest number of pairwise incompatible cuts. If visits at every cut are possible from $Qp$, exactly $W(v)$ states suffice to supply them. So $W(v)>|Qp|$ guarantees that some prefix of $pv$ misses $q$. The cost studied here is

$$
B(q)=\min\{|p|+|v|:W(v)>|Qp|\}.
$$

The minimum allows every prefix and every choice of visit times. It charges the full test. Searching directly for a missed visit can finish earlier. The path added to the [interval construction](../ramp/) explains the difference. Many path points must remain in a short prefix image, even though the avoiding word can leave the path alone.

The proof also shows how to find more than $r$ incompatible cuts within $(2r-1)n$ letters. Since the sets of inputs supplying those visits are disjoint, one cut has at most $n/(r+1)$ predecessors. At $r=\lceil\sqrt n\rceil$ the remaining problem is eliminating that last group.

## Scope

Distinct final states reached from $q$ by suffixes give incompatible cuts. [Su’s general upper bound](https://hexagonmath.org/pdf/2612.02734v2) also uses separate continuations. The separation concerns only the displayed test. It gives no larger lower exponent for avoidance, and it leaves open arguments that exploit the identities of the remaining states.

## Replay

From the parent directory run `sh returns/replay.sh` with Python 3.10 or later and Lean 4.19.0. Set `LEAN_BIN` to an absolute executable path if needed.

- [Returns.lean](Returns.lean) proves disjointness in the form of a sum bound, extraction of an avoiding prefix using the [original definition](../../lean/StateAvoidance.lean), and existence of the incompatible cuts.
- [Barrier.lean](Barrier.lean) proves the width estimate from coverage by four starts on every short segment. It proves the finite lower bound on the cost given this coverage, the path height inequality and the price per swap. The exact minimum-supplier characterization, the binary construction, its structural properties, the verification of those hypotheses and the asymptotic comparison have written proofs. The [axiom reports](axioms.txt) cover the Lean results only.
- [The checker](check.py) compares first returns, cut counts and direct supplier searches on 15,498 word and table pairs from 246 labelled automata of orders two and three with target zero. It builds both binary rows at three larger orders, checks connectivity, composes resets, replays avoiding words and tests the path estimates on 1,059 inputs per table, including malformed words. The [stored results](certificates.json) are finite checks.

The note is an unrefereed part of the [state-avoidance investigation](../../). OpenAI Codex assisted with the proof, writing and verification.
