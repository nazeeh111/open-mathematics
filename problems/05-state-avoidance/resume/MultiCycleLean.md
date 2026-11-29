# Lean verification of the proper-basin criterion

[MultiCycle.lean](MultiCycle.lean) verifies the bounds in [the multi-cycle proof](multi-cycle.md) once the automaton supplies phase data for the chosen letter. A phase is an optional cyclic index in `Fin m`. Each application of the letter advances a present index by one modulo `m` and preserves an absent index. A proper basin is the set of states with a present index. This is a one-letter condition. The mathematical proof constructs this phase function for the basin of an actual cycle. The Lean theorems assume the phase function and its one-letter equation, then derive all transport and rotation length bounds.

| Theorem | Checked result |
| --- | --- |
| `escapeBasin` | A nonempty set of `r` distinct states in a proper set of size `b` has a path to its exterior of length at most `b − r + 1`, by strong connectivity and shortest-path counting. |
| `avoidFromAbsentPhase` | An absent phase yields an avoiding rotation of at most `m − 1` letters. |
| `avoidAfterSmallImage` | A prefix of length `t` and rank less than `m` yields avoidance in at most `t + m − 1` letters. |
| `avoidAfterSmallImageInProperBasin` | A prefix of rank at most `m` yields avoidance in at most `t + b` letters. |
| `avoidBoundInProperBasin` | If `t` is at most `n − 1`, the resulting word has length at most `2n − 2`. |

The proper-basin theorems require strong connectivity and the supplied rank-bounded prefix. They have no synchronization assumption and no premise about a short hitting word. The short-image theorem with rank strictly below the cycle length also omits strong connectivity and basin properness. The formal target can be any state with a present phase.

The [acceptance file](MultiCycleAcceptance.lean) restates the escape and three prefix results with `List.foldl` and the explicit phase equation. Its axiom guards require only `propext`, `Classical.choice`, and `Quot.sound`.

Run from `resume` with Lean 4.19.0.

```sh
(cd ../lean && lake build StateAvoidance)
entry="$(cd .. && pwd)"
olean_dir="$(mktemp -d)"
export LEAN_PATH="$entry/lean/.lake/build/lib/lean:$olean_dir"
lean -o "$olean_dir/MultiCycle.olean" MultiCycle.lean
lean MultiCycleAcceptance.lean
```
