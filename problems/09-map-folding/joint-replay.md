# A clean replay of the map-folding proofs

On 29 December 2026 a [fresh Linux build and kernel replay](https://github.com/nazeeh111/open-mathematics/actions/runs/52488614079/job/162380820812) checked both heights in a single Lean environment. The [research commit](https://github.com/nazeeh111/open-mathematics/tree/d8668efa8380fce7cc801ad48e5d0aa2e09ec287/problems/09-map-folding) and [runner commit](https://github.com/nazeeh111/open-mathematics/tree/8bf770026f1637e6ca61b3235b6cf44b3bceae28/.github/workflows/verify-09.yml) have the same Git tree for the problem directory, `b87952a69ed3c01b69ac934566f30bb1e5099f04`.

## What passed

| Kernel replay | Count |
| --- | ---: |
| Original three-row modules | 161 |
| Additional modules | 342 |
| Modules together | 503 |
| Logical declarations replayed | 15,642 |
| Theorems among them | 11,164 |

The dependency audit reported only `propext`, `Quot.sound` and `Classical.choice`. The final invocation of [KernelReplay](lean/KernelReplay.lean) started from Lean and Std. It submitted the logical declarations from both developments to that kernel environment. The initial three-row dependency audit ran separately. The runner checked that each compiled project module was replayed and that the tracked inputs kept the same checksums.

* **Three rows.** [PhysicalClassification](lean/PhysicalClassification.lean) proves NP-completeness on binary words in the project's one-tape model. [HeightLanguage](lean/HeightLanguage.lean) identifies the static folding language at height three. The comparison with textbook NP is written out in the three-row paper.
* **Two rows.** [BoundaryTarget](lean/BoundaryTarget.lean) gives a polynomial clock for the interval test and [WordSound](lean/WordSound.lean) proves that every accepted word folds. [ResidualCore](lean/ResidualCore.lean) reduces a missed word to a path without a matching. [FirstDivision](lean/FirstDivision.lean) proves the existence of an initial split on every full core with more than two straight steps. It describes two obstructions after restriction. Excluding both would prove completeness.

## Reproduce the checks

Use Lean 4.19.0 (commit `6caaee842e94`), Python 3.10 or later, a C compiler and a C++17 compiler. Run these commands from the problem directory or from `anc/` in the source package.

```sh
set -eu
unset GRID_BUILD
d=$(mktemp -d)
sh boundary/check.sh "$d/orders" 11
python3 -B boundary/chain_example.py
python3 -B boundary/wide_example.py
python3 -B boundary/counterexamples.py
python3 -B boundary/windows.py
python3 -B boundary/returns.py
python3 -B boundary/closure.py
python3 -B boundary/divisions.py
python3 -B boundary/check_trace.py --lean "$d/Examples.lean"
sh verify-two-rows.sh "$d/both"
export LEAN_PATH="$d/both/additions:$d/both/base"
lean -j1 -s 131072 -DwarningAsError=true "$d/Examples.lean"
sed 's/Free o 6 8 1/Free o 6 8 0/' lean/ENWSTrace.lean > "$d/WrongBalance.lean"
if lean -j1 -s 131072 -DwarningAsError=true "$d/WrongBalance.lean" > "$d/rejected.log" 2>&1
then
    printf '%s\n' 'The incorrect balance was accepted.'
    exit 1
fi
grep 'error: type mismatch' "$d/rejected.log"
```

The order enumeration and the interval test agree through width 11. At width 11 the run checked 25,540,922 orders and found 764,214 positive words among 1,048,576 with the first seam fixed. The Python programs also check the examples in the paper. The trace check tests decoding on 16,383 binary strings, covers both seam choices on 10,922 inputs through width seven and generates ten Lean examples covering the twelve rules. The final negative control changes the balance on the interval $[6,8)$ in the five-column certificate. Lean rejects that change.

The clean build regenerates the three-row certificates. This includes checking 41 LRAT refutations, comparing the original recognizer on 13 fixtures, accepting a valid stack, rejecting an invalid transfer and checking the binary compiler on 15 inputs, eight malformed. The finite comparisons test the implementations and examples. The all-width statements are the theorems linked above.
