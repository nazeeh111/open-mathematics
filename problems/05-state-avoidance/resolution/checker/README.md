# Separate replay (not by a third party) of the concrete binary DFA

This checker reconstructs the clock and gate as two explicit 20,481-entry
transition rows. State 0 is the target. The next 10,240 states make up
the outer cycle and the final 10,240 make up the guard cycle.

Run with Python 3.10 or later.

```sh
python3 -B verify.py | diff -u verified.txt -
```

The replay checks the following claims against the explicit rows.

- Forward and reverse reachability from the target cover all states.
- Each deletion word acts as specified on every post-gate anchor,
  and their composition with the active gate resets the full state
  set to the guard anchor.
- Every exponent modulo 10,240 gives the claimed gate-block action.
- Every tuple of up to four low affine constants admits the low-bit
  assignment. For each possible affine slope and window offset,
  every constant class gives the stated cut bound.
- For a fixed adversarial collection of schedules with up to four
  delayed blocks ending at the active block, the interval and bit
  procedure picks an outer source whose actual binary trajectory
  reaches the target at the last block. The collection includes every
  one-step boundary offset followed by the active block, Cartesian
  combinations of representative offsets and rotations, and seeded
  schedules refined for more cuts and shorter constant-history runs.

The sampled schedules exercise the algorithm and the transition
interpretation. The interval argument in the proof establishes
survival for every schedule with up to four delayed blocks. The final
length figure is a proved lower bound, with the exact shortest
avoiding length left undetermined.
