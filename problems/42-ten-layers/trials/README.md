# Resuming the constructive search

This is a development checkpoint. The saved candidate fails 42 of the 19,683 possible words after its first matching and 410 of the 262,144 original inputs. It supplies no depth bound.

From the problem directory, use Python 3.10 or later to check the data. The optional continuation requires a C++17 compiler supporting the GCC or Clang bit-count builtins.

~~~sh
python3 -B trials/resume.py
python3 -B trials/resume.py --controls --work .trial --until 30001
python3 -B trials/resume.py --work .trial --until 30002
~~~

The first command checks the archived population and the candidate using bit columns. It separately checks all 1,421 distinct nine-wire circuits used as templates. The next command loads the saved state at cycle 30,000 into a fresh directory, runs the controls and advances one cycle. Subsequent commands use that same directory with a higher absolute target. Choose a separate directory for each run. The program replaces its own state at twenty-cycle intervals and at the target. It writes a winning network only on success, then checks it with [the scalar checker](../check.py). Floating-point choices can differ between builds.

## What the archive contains

[The compressed data](checkpoint.json.xz) is an XZ-compressed JSON document with three fields. The first two are plain text. In partner strings the position of a character is the wire, its value is the partner, and a wire paired to itself is idle.

* `candidate` contains the best saved layer list, with one-based wire numbers.
* `checkpoint` starts with the random state, cycle, accepted moves, attempted moves, number of two-layer optimizations outside individual moves and number of evaluated candidates. The remaining lines describe the 88 retained networks. Each has ten consecutive rows of eighteen letters starting at A.
* `templates` contains three lists of 650 pairs of nine-wire schedules. Each schedule is encoded by nine rows of nine digits starting at zero. The first list uses independent nine-wire circuits with altered timing. The others come from projecting and retiming seventeen- and eighteen-wire sorters. Sources include the networks in this project, Doğaç Eldenk's seventeen-wire example and [Bert Dobbelaere's tables](https://bertdobbelaere.github.io/sorting_networks.html). See the [reference license](../networks/LICENSE).

[The search](anneal.cpp) changes the first matching and the next seven layers, including crossings between the two halves. Some restarts use templates, others use random matchings. It evaluates moves on changing samples and uses dynamic programming on consecutive final blocks to choose the last two layers. A second optimization can score the last two layers using all first-layer words. The retained candidates are ordered by misplaced ones, failing words, failures with all wrong bits initially on one side, and total displacement. No prefix of the retained population is fixed, and there is no global comparator limit. No coverage or optimality claim follows from a heuristic run.
