# Testing a particular full cut during an excess search

At a pending four-swap cut in the history generator, the entire earlier word is fixed. For each of the sixteen subsets T of marked units, let H(T) be the number of ideals in the reversed earlier word supported on those men. The known term 16+S₋ in the [four-cut identity](sparse-upper.md) is exactly the sum of H(T) over these subsets. The six two-unit coefficients on this side are H(D)−1 for the six pairs D of units.

The [table generator](side-cap.py) replays the first-rotation and exact triple-cost bounds on the unknown side. Its eight-man cap at budget c is the smaller of the [unrestricted budget bound](joint-cut.txt) and 252, since one full perfect matching is absent on this side. For each possible labeled vector on the known side, retain every unknown-side coefficient vector passing the opposite-cell and shared-resource tests. Maximize the unknown-side score plus the complementary-pair term. This maximum at cost budget 48 minus the known head cost is an upper bound on the remaining contribution. It needs only a six-integer key. In particular a prefix can be discarded for an excess search if this bound plus the known sum of H(T) is at most 268.

Each line of the [table](side-cap.txt) has six coefficients in the order 01,02,03,12,13,23 followed by 49 bounds at budgets zero through 48. Reproduce it with `python3 side-cap.py | diff - side-cap.txt` after building the executable in the [first-rotation calculation](refined-four.md).

The [independent check](side-cap-check.py) reconstructs the reversed-prefix counts in both orientations at every full cut in the 880 recovered saturated words. All 8,504 oriented cuts gave a bound at least as large as their direct ideal count. [Output](side-cap-check.txt).
