# The counterexample and its verification

The target is state 0. A short input word may move an individual trajectory away from 0 many times. The theorem says that **for every word of fewer than 43,531 letters there is at least one starting state ending at 0**. The original conjecture allows only 40,960 letters on these 20,481 states.

| Artifact | What it establishes |
| --- | --- |
| [Paper](../paper.pdf) and [self-contained LaTeX](../paper.tex) | Complete argument for the counterexample and an explicit infinite family with single-state avoidance distance Ω(n log n) along its state counts. |
| [Transition table](dfa.json.gz) | Both total functions on all 20,481 states. The JSON arrays `a` and `b` use zero-based destination indices. Gate is `a`, clock is `b`. |
| [Automaton](lean/Automaton.lean) | Actual clock and gate, directed reachability witnesses, and an explicit reset word. |
| [Resolution](lean/Resolution.lean) and [acceptance](lean/Acceptance.lean) | Every word avoiding the designated state has at least 43,531 letters. Lean proves the negation of the [original quantified proposition](../lean/StateAvoidance.lean) over finite states and alphabets. |
| [Separate checker (by the author)](checker/) | Rebuilds both rows, verifies reachability, resets the full set, tests every gate phase, and checks the finite bit calculations and selected schedules against individual trajectories. |

## Replay

With Lean 4.19.0 on the executable search path, run from this directory

```sh
sh lean/replay.sh
(cd checker && python3 -B verify.py | diff -u verified.txt -)
```

Set `LEAN_BIN` to an absolute executable path if needed. The Lean script starts with fresh modules, uses the existing problem definition and the standard library, and checks the consumer theorem types and axiom lists. The final dependencies are `propext`, `Classical.choice` and `Quot.sound`. The variable-parameter asymptotic theorem has the written proof in the paper. The concrete disproof is fully kernel-checked.

Regenerate the uncompressed JSON and compare the table directly:

```sh
python3 -B checker/export_table.py | cmp - <(gzip -dc dfa.json.gz)
```

The last command uses Bash or Zsh process substitution. The three state ranges are 0, then 1–10,240 for the outer cycle, then 10,241–20,480 for the guard cycle. The [review record](review.md) describes the separate proof reviews, machine checks and status search.


## Build the manuscript

The paper is a single LaTeX file with an embedded bibliography. From the problem folder, `tectonic paper.tex` produces `paper.pdf`; two passes of `pdflatex paper.tex` also resolve its cross-references on a standard LaTeX installation.
