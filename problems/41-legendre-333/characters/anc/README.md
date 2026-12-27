# Two order-three actions on the signs

These files test signs at length 333. They assume two specific column
sums at length 37 and a common multiplier of 121 or 211. They do not
test all possible sign pairs.

## What is covered

* `profiles.py` checks the 25 representatives from the earlier projected
  census and regenerates 12 ordered pairs of row totals per representative.
  The inputs are in `inputs.json`. The two older exclusions imported in
  `previous.json` account for two of the 300 cases. The remaining 298
  are arranged into 174 lists with 274 different tests per action,
  partitioned into 3,758 rectangles across both actions.
* `paley_graph.cpp` and `graph_phase.hpp` place the signs of a first word,
  bound its Fourier coefficients using a grid, then solve equations on
  the negative positions of its partner.
* `check_graph.cpp` and `check_graph.hpp` instead place the exceptional
  sign of each mixed triple, apply half-plane bounds and expand the sign
  equations in the field with three elements. Both programs use the same
  final integer test. The two implementations can be run separately.
* `cosines.py` proves the error bounds on the trigonometric table using
  rational arithmetic. The search itself uses integers.

The source of the 25 representatives, the older exclusions and the
proof of their scope are in *Multiplier descent and the limits of
compression for Legendre pairs of length 333*, [paper](https://github.com/nazeeh111/open-mathematics/blob/20b92d3fdc5d0db145671b23ddc9a14172de5818/problems/41-legendre-333/paper.pdf).
Regenerating that earlier census is a separate calculation.

## Quick checks

Use Python 3.11 or later with assertions enabled. For the sign programs
use a C++17 compiler with the GCC or Clang bit operations. From this
directory run

```sh
python3 -B profiles.py
python3 -B graphs.py --smoke
```

The second command compares five small rectangles in both algorithms
and in a version that skips the preliminary geometric screen and directly
enumerates the free variables in the partner systems. The total number of
first words in this check is 988,140. It tests the implementations on real
inputs. A sample cannot certify an exhaustive exclusion.
