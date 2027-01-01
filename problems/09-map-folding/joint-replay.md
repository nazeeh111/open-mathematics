# Replaying the two-height map folding proof

**The [clean Linux run](https://github.com/nazeeh111/open-mathematics/actions/runs/53089503138/job/164397509228) passed on 1 January 2027.** One uninterrupted invocation of [KernelReplay](lean/KernelReplay.lean) rechecked 20,180 logical declarations, including 15,133 theorems in 600 project modules. It started from Lean and Std. The two heights share one kernel environment.

[Theorem statements](lean/TwoRows.lean) · [Reader’s guide](two-rows.md) · [Log extract](two-row/evidence/kernel.txt) · [Input checksums](two-row/evidence/inputs.sha256) · [Offline proof archive](two-rows-replay.tar.gz)

## What the result says

The binary input gives one mountain or valley for every internal unit crease. Neither an order nor an auxiliary comparison is part of the input. In [the definition of a stack](lean/RowExtension.lean), the creases on each side form a matching. Alternation is forbidden for any two edges of the same matching. [ConsecutiveRanks](lean/ConsecutiveRanks.lean) proves that allowing arbitrary gaps between ranks does not change existence.

* **Correctness and completeness.** `TwoRows.recognition` identifies the Boolean chart, the cyclic interval criterion and the one-tape parser with physical foldability on every bit string, including invalid lengths. `TwoRows.finite_decision` uses consecutive ranks and an existential width. The first implementation is [Morgan.Chart.accepts](lean/CyclicChart.lean).
* **Cost.** With $n$ columns and $m=2n$, `TwoRows.work` verifies $m$ rows of $2m+1$ positions with six Boolean entries per position. `TwoRows.schedule` gives exactly $4m^3+3m^2+n+1$ scheduled visits after a successful local test. It charges all candidates even if an implementation can stop early. The written RAM argument charges a constant number of word operations per visit in preallocated arrays. Neither the theorem nor that argument counts the instructions or allocations of the Lean runtime.
* **Storage.** [Morgan.Chart.Flat.correct](lean/FlatChart.lean) proves the same physical specification for a second executable. It packs six answers into one number below 64. For $m=2n$, each prefix sum is shifted by $2m$ and stored as an integer from 0 to $4m$. `Flat.layout` proves that the two arrays together contain $8n^2+6n+1$ entries. If the width fits in $k$ bits then $2k+4$ bits suffice for every stored value and address. These are bounds for the array contents. They exclude temporary objects and runtime overhead.
* **Complexity classes.** `TwoRows.classification` and `TwoRows.finite_classification` put two rows in P and prove three rows NP-complete under deterministic polynomial many-one reductions. They also give the equivalence between polynomial recognition for three rows and P = NP. The [clock](lean/BoundedCode.lean), [machines](lean/ClockedMachine.lean), [transducers](lean/MachineTransducer.lean) and [definitions of P and NP-completeness](lean/MachineCompleteness.lean) are shared. Lean proves a polynomial bound on actual steps of a deterministic one-tape machine deciding the two-row language. The machine uses a more conservative schedule than the RAM chart. The identification with textbook complexity classes is a written argument in the [three-row paper](grid-hardness.pdf).
* **Proof boundary.** This is static, fully assigned flat foldability. The Lean proof is for the new interval algorithm. It does not certify a continuous motion, the literal Demaine–Liu–Morgan strip search, the cost of compiling Lean, or the Python, C++ and JavaScript programs.

## Run the proof

Use Lean 4.19.0 (commit `6caaee842e94`), `leanc`, a C compiler and Python 3.10 or newer. The scripts use only the standard libraries. Start in the problem directory, or extract [the replay archive](two-rows-replay.tar.gz) and enter its `two-rows` directory. The separate [arXiv archive](two-rows-arxiv.tar.gz) is for typesetting only.

```sh
set -eu
unset GRID_BUILD
export ELAN_TOOLCHAIN="$(cat lean/lean-toolchain)"
d=$(mktemp -d)
sh verify-two-rows.sh "$d/both" > "$d/replay.log" 2>&1
tail -n 5 "$d/replay.log"
python3 -B two-row/audit.py "$d/replay.log"
```

The last line of the replay should be

```text
Kernel replay passed for 20180 declarations in 600 modules, including 15133 theorems.
```

The **161 base modules** include the unchanged three-row proof. The build regenerates its positive and negative certificates and verifies 41 LRAT refutations. [The runner](verify-two-rows.sh) then compiles **439 additional modules** with warnings treated as errors. The final replay rejects unexpected postulates, admissions and skipped theorems. Its axiom audit found only `propext`, `Quot.sound` and `Classical.choice`. It skipped 7,894 nonlogical compiler declarations and checked 53 duplicate equation theorems for identical statements and proofs.

To try the compiled Lean decision and check the negative control, continue in the same shell.

```sh
export LEAN_PATH="$d/both/additions:$d/both/base"
lean -j1 -s 131072 --run lean/TwoRowCLI.lean 1110101111010 1000010000001
lean -j1 -s 131072 --run lean/TwoRowCLI.lean flat 1110101111010 1000010000001
python3 -B boundary/check_trace.py --lean "$d/Examples.lean"
lean -j1 -s 131072 -DwarningAsError=true "$d/Examples.lean"
sed 's/Free o 6 8 1/Free o 6 8 0/' lean/ENWSTrace.lean > "$d/WrongBalance.lean"
if lean -j1 -s 131072 -DwarningAsError=true "$d/WrongBalance.lean" > "$d/rejected.log" 2>&1
then
  echo 'The invalid certificate was accepted.'
  exit 1
fi
grep 'error: type mismatch' "$d/rejected.log"
```

Both layouts give `fold` and `no fold`. The altered ENWS balance must fail. [ArticleExamples](lean/ArticleExamples.lean) separately proves that NENWS folds and NEWS does not, including a proof of the geometric obstruction independent of the parser.

## What was replayed

The [research snapshot](https://github.com/nazeeh111/open-mathematics/tree/e843f9e5202fc56bb5b2c8ddd8975ee1d3852ab6/problems/09-map-folding) and the [verification commit](https://github.com/nazeeh111/open-mathematics/tree/259fca5b98d709054533dab2b0c09754aa288083/problems/09-map-folding) have the identical problem tree `5fde3e6e487273b46be449122fac52ccfd1e4cf3`. Those snapshots pin the executable proofs. The current paper, guides and separate distribution archives accompany them. The [Linux workflow](https://github.com/nazeeh111/open-mathematics/blob/259fca5b98d709054533dab2b0c09754aa288083/.github/workflows/verify-09.yml) verifies the Lean distribution digest, checksums the tracked files before and after the build and compares the replayed module count with the compiled file count.

The log extract retains the theorem dependency lines, actual binary test output, every module line and the joint kernel totals. It omits timestamps and routine build output. Run `python3 -B two-row/audit.py` to check the pinned inputs, module membership, dependencies reported for the main theorems and declaration totals against this extract. A log check alone does not replay a proof. The older [515-module record](https://github.com/nazeeh111/open-mathematics/blob/89cedcaa7db3d226a13aa961950437c2499d49ae/problems/09-map-folding/joint-replay.md) predates the proof of completeness.

## Independent finite checks

| Test | Range | What was compared |
| --- | --- | --- |
| [Lean on raw bits](two-row/checks/compare_lean.py) | All 131,071 strings through length 16 | Both Lean executables agreed with direct order enumeration. All 56,173 malformed lengths were rejected. |
| [Python](two-row/evidence/assignments.txt) | All compass words through 8 columns | Enumerate legal orders independently by tracing open arches. Also check every raw assignment through 5 columns. |
| [Literal grammar](two-row/evidence/grammar.txt) | 21,844 candidate cap words and 5,461 compass words | Compare signed derivations with the Boolean rules and test the choices of cut. |
| [Constructed ranks](two-row/evidence/orders.txt) | All words through 8 columns and samples through 72 | Check ranks directly, reverse every positive witness and reject mutations. |
| [C++](two-row/evidence/census.txt) | All 1,398,101 compass words through 11 columns | Compare a separate implementation with [all noncrossing orders](boundary/physical.cpp) up to reversal. |
| [Browser solver](two-row/evidence/browser-solver.txt) | All 87,381 words through 9 columns | Compare the JavaScript decisions and reconstructed ranks with the physical census. |

At width 11 the enumerator produced 25,540,922 orders after fixing one orientation. Of 1,048,576 compass words, 764,214 fold and 284,362 do not. The all-width proof is independent of these experiments.

To repeat the finite comparisons use a C++17 compiler and, for JavaScript, Node.js 18 or newer.

```sh
python3 -B two-row/checks/compare_lean.py --width 6
sh two-row/checks/run.sh "$d/intervals" 11
sh boundary/check.sh "$d/earlier" 11
```

The first command uses the build and `LEAN_PATH` above. The other two need no Lean installation. The width-11 enumeration is the longest part. For a shorter run use 8 as the last argument to each shell script.

## Rebuild the paper and archives

```sh
python3 -B package_two_rows.py --logs "$d/typeset"
python3 -B two-row/replay.py
```

The first command runs pdfLaTeX three times in each of two fresh directories, once from the source and once from the extracted arXiv archive. It checks the final logs and requires the two PDFs to match. The figures are native TikZ and the references are in the source. The second command assembles the offline proof package and checks every member. Add `--check` to compare with existing files on the same toolchain. Differences in TeX distributions or compression libraries can change the bytes. The released PDF was built with pdfTeX 1.40.29 from TeX Live 2026.

## Review and scope

Independent Codex readers reconstructed the two directions, the normalization proof, the corner cancellations and the cost count. They caught a greedy first-piece choice in a development parser, the need to prove linearity for entire exterior subtrees, and the empty-gap case of reconstruction. The corrected code includes the ENEN regression. Separate reviews checked the raw bits, widths, rank and machine definitions against the theorem statements. The later flat storage implementation was checked by kernel replay and the raw input comparison. These were bounded independent AI readings. They do not represent journal peer review or an endorsement by the people credited for the earlier algorithms.
