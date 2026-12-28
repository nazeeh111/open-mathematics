# A clean replay of the map-folding proofs

On 28 December 2026, a [fresh Linux build and kernel replay](https://github.com/nazeeh111/open-mathematics/actions/runs/52208916449/job/161447883636) checked both heights together. The build used [these sources](https://github.com/nazeeh111/open-mathematics/tree/6ffc9fb9d56a1e08e3367dcf4d0b1eb7e1f3571e/problems/09-map-folding). The [test commit](https://github.com/nazeeh111/open-mathematics/commit/61119d4d83d3533f251797420a334fd2bece1dc0) added only the runner instructions. Both commits have the same Git tree for this directory, `bb9da34f3778a2a1e7cf252b54c1b470698cd54e`.

## What the run established

* **Three rows.** [PhysicalClassification](lean/PhysicalClassification.lean) proves NP-completeness for the static problem on binary words in the project's machine model. [HeightLanguage](lean/HeightLanguage.lean) identifies the language at height three. The comparison of the machine model with textbook NP is a written argument.
* **Two rows.** [BoundaryTarget](lean/BoundaryTarget.lean) proves a polynomial time bound for the interval test. [WordSound](lean/WordSound.lean) proves that an accepted word has a valid order of all the cells. [ResidualCore](lean/ResidualCore.lean) gives a necessary condition for a false negative. [WindowAlternative](lean/WindowAlternative.lean) shows what can prevent a matching inside a shortest failing interval. It remains to prove that no foldable word is missed.
* **Scope.** The final invocation of [KernelReplay](lean/KernelReplay.lean) began with Lean and Std. It submitted the logical declarations from the three-row and two-row developments to the same kernel environment. The initial three-row dependency audit was separate. The counts below refer to the single final replay. They apply to the identified sources.

The log records 459 distinct modules, including 161 from the original development. The proof dependencies were limited to the standard axioms `propext`, `Quot.sound` and `Classical.choice`.

```text
Dependencies checked for all 10519 theorem declarations in 459 project modules.
Combined dependencies: #[propext, Quot.sound, Classical.choice]
Skipped 7053 nonlogical compiler declarations.
Checked 53 repeated equation theorems against earlier proofs.
Kernel replay passed for 14777 declarations in 459 modules, including 10519 theorems.
```

## Reproduce the checks

Use the pinned Lean 4.19.0 toolchain (commit `6caaee842e94`), Python 3.10 or later, a C compiler and a C++17 compiler. From this directory run the following with an empty output directory.

```sh
unset GRID_BUILD
d=$(mktemp -d)
sh boundary/check.sh "$d/orders" 11
python3 -B boundary/counterexamples.py
python3 -B boundary/windows.py
python3 -B boundary/chain_example.py
python3 -B boundary/wide_example.py
sh verify-two-rows.sh "$d/both"
```

The first command that runs a test compares two-row rank insertion against the interval table. At width 11 it enumerated 25,540,922 orders and found 764,214 positive words among 1,048,576 with the first seam fixed. The Python commands check the examples, including the 24- and 36-column intervals and the 38-, 144- and 278-column orders. These are finite tests.

The last command rebuilds the project without a prior map-folding build. This includes checking 41 LRAT refutations, comparing the original recognizer on 13 fixtures, accepting a valid stack, rejecting a transferred stack and checking the binary compiler on 15 inputs, eight malformed. The runner also compared checksums of the tracked inputs before and after the run.
