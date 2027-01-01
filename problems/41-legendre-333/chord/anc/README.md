# Order-three changes of the signs

A cycle of three signs is either constant or contains a single minority sign. The paper counts the nonconstant cycles. The two tests have different hypotheses.

* For a word of a solution whose own periodic autocorrelation is invariant under the linear part of the permutation, one through eight nonconstant cycles are impossible.
* For two affine permutations of order dividing three with the same linear part, count both words together. One through three nonconstant cycles are impossible. No multiplier is assumed.

Both statements allow zero. Neither gives a solution or an unrestricted nonexistence proof.

## Verification

Run these commands from this directory with Python 3.11 or later. Assertions must be enabled. The first command uses only the standard library. The others also require a C++17 compiler named `c++` or specified by the environment variable `CXX`.

```sh
python3 -B audit.py
python3 -B replay.py --smoke
python3 -B replay.py --all --cache /path/to/working-directory
```

The audit checks the order-37 margins, the counts before symmetry reductions, all 1,612 recorded responses at 111, all 555 final trace records at 333 and agreement of the two joint counts by input. The default audit can catch a wrong sign or a missed final test. A stored table cannot by itself prove that the searches are exhaustive. To repeat the coverage calculations use the last command. It has 107 tasks. Give the cache a new directory for an independent run. Reuse it after an interruption. Each result has a checksum and a key that covers the program, compiler command, executable, arguments and input. The cache holds only completed tasks. Run one copy of the driver per cache. The default is one worker. To run independent tasks together add `--workers 2` or choose another positive count.

The short replay runs both programs at each level, including positive controls in the trace code, two complete joint cases and the first small orbits. The following examples select individual calculations.

```sh
python3 -B replay.py --margin 8
python3 -B replay.py --projections 8
python3 -B replay.py --signs 1 8
python3 -B replay.py --joint 4
```

## How to read the calculation

The archive `records.json.xz` contains one JSON object compressed with XZ. Positions, cost indices and action codes start at zero unless indicated.

| Key | Entries |
|---|---|
| families | Nonzero cost, 36 entries of the median-subtracted changes in powers-of-two order, and 37 actual column sums in index order. These rows are sorted by cost and change. |
| margins | For costs 1 through 8, first program's visits before the final cyclic comparison, orbits, residues giving small odd entries, verified margins, unresolved systems. |
| project | Cost, assignments, tested after symmetry, responses, singular systems, patterns with three identical rows. The zero pattern is counted and handled separately at length 333. |
| alternate | Cost, assignments, tested after symmetry, candidates and unresolved systems in the other program. |
| entries | Margin number (0 for the invariant case, otherwise one-based in families), cost and two length-111 vectors. The first gives the change and the second the scaled primitive component. |
| signs | Action, cost, number before reductions, shapes, representatives tested, possible scaled components, survivors and unresolved systems. |
| trace | Action, cost, original count, shapes, representatives tested, passed the first field, passed all trace tests. |
| remaining | Action, cost, proposed trace and then an alternating list of sites and signs. The trace tests are followed by the independent rectangle test. |
| joint | First coefficient, second defect vector and the two lists of results by the central entry of the second word. |

The action codes 0, 1 and 2 mean multiplication by 10, 121 and 232. Code 3 means multiplication by 10 followed by addition of 111. The prime-field formulas use integers. A singular linear system is never treated as an exclusion unless an inconsistent equation is found.

At length 37, `margin.cpp` visits median representatives. `check_margin.cpp` starts from directed differences. Both recover the same 487 nonzero patterns and their margins up to the allowed rotations. At 111, `project.cpp` and `circle.hpp` evaluate the primitive characters using the cyclic index. `check_project.cpp` evaluates characters by row and column in a different set of prime fields. It solves directly for the original letters in each column.

At 333, `signs.cpp` uses the reconstruction identity, while `trace.cpp` computes a trace from the three sides of the triangle. They use different representative choices. In `rectangles.py`, multiplication by the two differences of shifts removes every frequency of smaller order. Of the 555 trace records, 553 fail with the adjacent columns. A second column comparison rejects the other two. To inspect the recorded data, use only the standard library.

```py
import json, lzma
from pathlib import Path
rows = json.loads(lzma.decompress(Path("records.json.xz").read_bytes()))
print(rows["remaining"][-1])
```

For the joint calculation, `joint.py` and `joint.cpp` eliminate the first set of invariant entries and bound the energy by completed squares. `direct.py` and `direct.cpp` use the original coordinate values and minimize a quadratic form on the unassigned entries. The two checks agree for all 214 inputs to the final enumeration. The lists in each record give the case number or first coefficient, the second central value, the number of prefixes visited, then for the first implementation an additional count at the last coordinate, followed by the number with the required energy and the number also passing all the lag tests.

The Lean file `Chord.lean` in the companion repository checks the three-cycle count, the transport of correlation, two character identities, a conditional energy bound and two norm identities. The finite searches and the number field argument are separate.
