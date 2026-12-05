# Lean replay of the Bellman potential identity

[Telescoping.lean](Telescoping.lean) checks the algebra and finite-flow summation in [the adjacent increment argument](../increment.md).

- `bellmanLocal` proves the weighted supporting-line error identity at an interior state. Its real parameter `r` is the number of rejections remaining, and `α` is the conditional acceptance probability.
- `pairing_next` moves the potential pairing across a single layer with accept/reject pushforward. The successor maps can vary by layer and need not be injective.
- `telescope` sums arbitrary local reward and error terms over the horizon.
- `bellmanTelescope` uses an initial unit mass at the root and a zero terminal potential to express the accumulated weighted error as root potential minus the accumulated reward.

The expected-reward Bellman recurrence and marginal-difference relation enter as hypotheses of the local identity. The global theorem uses local equalities at all states, including the zero-error boundary cases, as inputs. The scope is the exact algebra and occupancy accounting. Subgradient nonnegativity, optimizer stationarity, and the adjacent comparison require separate arguments.

Replay from the workspace root in zsh with Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`:

```zsh
paths=(.ym-formal-stage/clean-lake/.lake/packages/*/.lake/build/lib/lean)
export LEAN_PATH=${(j.:.)paths}
.ym-formal-stage/toolchain/lean-4.19.0-darwin_aarch64/bin/lean \
  .prophet-58/problems/22-multi-unit-prophet-inequality/extremal/increment-lean/Telescoping.lean
```
