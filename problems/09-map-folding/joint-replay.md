# Replaying the two-height map folding proof

**The [clean Linux run](https://github.com/nazeeh111/open-mathematics/actions/runs/53167538345/job/164641895583) passed on 1 January 2027.** One uninterrupted invocation of [KernelReplay](lean/KernelReplay.lean) rechecked 21,203 logical declarations, including 15,818 theorems in 626 project modules. It started from Lean and Std. The two heights share one kernel environment.

[Theorem statements](lean/MapClassification.lean) · [Reader’s guide](two-rows.md) · [Kernel log](two-row/evidence/kernel.txt) · [Comparison log](two-row/evidence/comparison.txt) · [Input checksums](two-row/evidence/inputs.sha256) · [Offline proof archive](two-rows-replay.tar.gz)

## What the result says

The binary input gives one mountain or valley for every internal unit crease. Neither an order nor an auxiliary comparison is part of the input. In [the definition of a stack](lean/RowExtension.lean), the creases on each side form a matching. Alternation is forbidden for any two edges of the same matching. [ConsecutiveRanks](lean/ConsecutiveRanks.lean) proves that allowing arbitrary gaps between ranks does not change existence.

* **Correctness and completeness.** `TwoRows.recognition` identifies the Boolean chart, the cyclic interval criterion and the one-tape parser with physical foldability on every bit string, including invalid lengths. `TwoRows.finite_decision` uses consecutive ranks and an existential width. The first implementation is [Morgan.Chart.accepts](lean/CyclicChart.lean).
* **Encoding.** [`MapFormats.both_encodings`](lean/FrameDichotomy.lean) gives the dichotomy on the raw words and on the actual binary codes for the grouped labels. The [comparison](#compare-the-two-algorithms) describes how to run the external checks.

### Three measures of time

* **Visits.** With $n$ columns and $m=2n$, [`TwoRows.schedule`](lean/TwoRows.lean) gives $4m^3+3m^2+n+1$ visits after a successful local test. This includes setup, all candidates and the final scan. For ENWS the result is 4,306.
* **Word instructions.** [`TwoRows.dichotomy`](lean/MapClassification.lean) gives the physical answer, a cubic bound, quadratic capacity and logarithmic word size. The fixed [instruction trees](lean/RAMCode.lean) charge arithmetic, comparisons, range-checked loads, selections and bounded scans. The [controller](lean/RAMSchedule.lean) charges stores and loop steps. It evaluates both sides of a selection and pads each inner scan to $2m+1$ positions. [Safety](lean/RAMSafety.lean) covers even the unused values. The accounting counter never enters the computation.
* **One-tape steps.** [`TwoRows.finite_classification`](lean/TwoRows.lean) puts two rows in P and makes three rows NP-complete. It proves polynomial recognition at height three equivalent to P = NP. The [machine](lean/ClockedMachine.lean), [reductions](lean/MachineTransducer.lean) and [classes](lean/MachineCompleteness.lean) are identical for both heights. The tape clock is polynomial. The cubic estimate applies to the word program.

For $N$ raw bits let $n=\lfloor(N+2)/3\rfloor$. [`RAM.count`](lean/RAMExact.lean) proves the following exact instruction counts for the padded program.

| Case | Instructions |
| --- | --- |
| Length or local test fails | $131+324n$ |
| Initial test succeeds | $1{,}028{,}160n^3+654{,}184n^2+120{,}322n+140$ |

The program uses $2\lfloor\log_2(N+1)\rfloor+10$ bits per word. A [flat array](lean/FlatChart.lean) packs six flags at each address. A second array holds signed prefix sums shifted by $2m$. The two regions have combined capacity $8n^2+6n+1$ words. They exclude the read-only input and the fixed registers. These are operational bounds for the stated machine. They do not measure the Lean compiler, heap or elapsed time.

The [three-row paper](grid-hardness.pdf) gives the written comparison with textbook complexity classes. The formal results concern static stacks. Continuous motion, the original thesis pseudocode and the Python, C++ and JavaScript implementations are outside the Lean statements.

## Run the proof

Use Lean 4.19.0 (commit `6caaee842e94`), `leanc`, a C compiler and Python 3.10 or newer. The scripts use only the standard libraries. Start in the problem directory, or extract [the replay archive](two-rows-replay.tar.gz) and enter its `two-rows` directory. After extraction, `shasum -a 256 -c SHA256SUMS` checks the files listed in the archive. The separate [arXiv archive](two-rows-arxiv.tar.gz) is for typesetting only.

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
Kernel replay passed for 21203 declarations in 626 modules, including 15818 theorems.
```

The **161 base modules** include the unchanged three-row proof. The build regenerates its positive and negative certificates and verifies 41 LRAT refutations. [The runner](verify-two-rows.sh) then compiles **465 additional modules** with warnings treated as errors. The final replay rejects unexpected postulates, admissions and skipped theorems. Its axiom audit found only `propext`, `Quot.sound` and `Classical.choice`. It skipped 8,528 nonlogical compiler declarations and checked 64 duplicate equation theorems for identical statements and proofs.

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

The [research snapshot](https://github.com/nazeeh111/open-mathematics/tree/079126753a85e12753208811a4cc5b8e0d054c4d/problems/09-map-folding) and the [verification commit](https://github.com/nazeeh111/open-mathematics/tree/d9a3e835e88ae3aa80f11d64032bb862b90dedd7/problems/09-map-folding) have the identical problem tree `0110318f60bdb42ff62bc85d84694ab2efaae4cf`. Those snapshots pin the executable proofs. The current paper, guides and separate distribution archives accompany them. The [Linux workflow](https://github.com/nazeeh111/open-mathematics/blob/d9a3e835e88ae3aa80f11d64032bb862b90dedd7/.github/workflows/verify-09.yml) verifies the Lean distribution digest, checksums the tracked files before and after the build and compares the replayed module count with the compiled file count.

The log extract retains the theorem dependency lines, actual binary test output, every module line and the joint kernel totals. It omits timestamps and routine build output. Run `python3 -B two-row/audit.py` to check the pinned inputs, module membership, dependencies reported for the main theorems and declaration totals against this extract. A log check alone does not replay a proof. The older [515-module record](https://github.com/nazeeh111/open-mathematics/blob/89cedcaa7db3d226a13aa961950437c2499d49ae/problems/09-map-folding/joint-replay.md) predates the proof of completeness.

## Compare the two algorithms

The [joint repository](https://github.com/edemaine/lean-mapfolding/tree/a8e094c1c2a65634d0bfc2f6332c916cdc3f1342) by Nazeeh Abdul-Hadi, Erik D. Demaine, Ryuhei Uehara and Yushi Uno proves a classification for fixed and variable heights using cslib-frontier multitape machines. Its [Horn criterion](https://github.com/edemaine/lean-mapfolding/blob/a8e094c1c2a65634d0bfc2f6332c916cdc3f1342/MapFolding/HornCorrectness.lean) and [cached algorithm](https://github.com/edemaine/lean-mapfolding/blob/a8e094c1c2a65634d0bfc2f6332c916cdc3f1342/MapFolding/FastCorrectness.lean) use the repaired strip argument. This repository proves the cubic interval result on a separate one-tape and word RAM development.

The comparison has three parts.

1. **Same labels and ranks.** [`MapFormats.same_ranks`](lean/LabelOrder.lean) keeps each rank while permuting and complementing the bits. [`MapFormats.Public.agree`](two-row/joint/PublicStacks.lean.in) compares the actual directed sides, lower and upper endpoints and all crossing tests for every height.
2. **Same binary codes.** [`MapFormats.both_encodings`](lean/FrameDichotomy.lean) classifies both the original words and the framed codes in one tape model. The conversions are polynomial-time many-one reductions in both directions for every fixed height at least two. The code language rejects all strings outside the image of a valid pair. The [joint encoder](https://github.com/edemaine/lean-mapfolding/blob/a8e094c1c2a65634d0bfc2f6332c916cdc3f1342/MapFolding/Abstract.lean) includes the unary width, field delimiters and Boolean tags.
3. **Same verdict.** The 4.19 check proves [`Public.decisions`](two-row/joint/PublicCode.lean.in). The 4.37 check identifies the encoder by definitional equality and connects the [same source predicate](two-row/joint/SharedCode.lean.in) to Horn acceptance and the cached solver in [`CheckEncoding`](two-row/joint/CheckEncoding.lean.in). The cross-version link is a comparison of source definitions. Each side has its own kernel. The common object is the set of accepted maps. The proof does not require a simulation between the two machine libraries or a matching of individual chart entries with Horn atoms.

To try the formats with the preceding Lean 4.19 build, run

```sh
lean --run lean/FormatCLI.lean group 2 1110101111010
lean --run lean/FormatCLI.lean raw 2 5 0110000000101
code=$(lean --run lean/FormatCLI.lean pack 2 1110101111010)
lean --run lean/FormatCLI.lean unpack 2 "$code"
lean --run lean/FormatCLI.lean decide "$code"
```

The first line gives `5 0110000000101`. The reverse translations return `1110101111010`. The final verdict is `fold`.

### Optional check against the public joint project

The main archive is self-contained. For the comparison only, obtain a fresh checkout of the pinned public sources. The [4.19 driver](two-row/joint/compare_joint.py) checks the digest of `Abstract.lean` and takes its geometric declarations verbatim. It supplies the usual notation for the naturals and the definition of injectivity in the Std-only environment.

```sh
repo="$d/joint"
rev=a8e094c1c2a65634d0bfc2f6332c916cdc3f1342
git init -q "$repo"
git -C "$repo" remote add origin https://github.com/edemaine/lean-mapfolding.git
git -C "$repo" fetch -q --no-tags --depth=1 origin "$rev"
git -C "$repo" checkout -q --detach "$rev"
python3 -B two-row/joint/compare_joint.py "$repo" "$d/comparison" --replay
```

For the native check use Lean 4.37.0-rc2 and Lake. With Elan, the subshell below selects the joint checkout’s toolchain. The first command fetches the locked packages and Mathlib cache, checks 29 order-file digests as one collection, and builds the classification and solver. It replays the joint modules over the external library imports. As in the joint project, the replay separates four expensive groups and excludes unsafe and partial declarations. The [driver](two-row/joint/reproduce.py) raises the Lean memory limit from 2 to 12 GiB for Linux. The pinned public library emits linter and deprecation warnings. Its tracked sources stay unchanged.

```sh
(
  unset LEAN_PATH
  export ELAN_TOOLCHAIN="$(cat "$repo/lean-toolchain")"
  python3 -B two-row/joint/reproduce.py "$repo" "$d/reproduced" --prepare
  python3 -B two-row/joint/compare_native.py "$repo" "$d/native"
)
```

The [comparison log](two-row/evidence/comparison.txt) records a separate 579-module replay for the geometric comparison under Lean 4.19. Under Lean 4.37, the joint project rechecks 427 modules in groups. A [second pass](two-row/joint/NativeReplay.lean.in) checks all 66 declarations in the five comparison modules over the joint library, including 41 theorems. The different replays share dependencies, so their totals overlap.

### Why six columns matter

The joint implementation decides all 9,362 assignments of widths one through five during preprocessing. Its 674 positive answers agree with the independent stack census and the interval test. [Six columns](two-row/joint/compare_native.py) are needed to exercise the joins. Fixing the first seam to valley leaves 1,024 locally valid words. Of these, 982 fold and 42 fail. The eight words of the form `aEbWc`, where $a,b,c$ are N or S, reach the search. Only `NESWN` and `SENWS` fail among those eight.

For these eight cases the driver evaluates the public Horn recurrence on a smaller table. A cut has three possible places to attach a branch, called ports. An active port must face a boundary arc containing a station. An inactive port must face no station and pass the cap test. Discard candidates that violate either condition. Twice more, remove any candidate with an active port that has no possible neighbour in the remaining set.

Why can this be done **before** solving the recurrence? Every vertex of a solution passes the first test. At each subsequent pass, its actual neighbour in the solution is still present. The proof transfers each branch to the new table. In the other direction every solution in the smaller table lifts to the original one. [`Filtered.opening_iff` and `Filtered.exact_result`](two-row/joint/Filtered.lean.in) establish these facts for every opening and every word. The [test driver](two-row/joint/SixColumns.lean.in) receives only the labels.

Here are two words with the last two rays interchanged. In the [strip algorithm](https://github.com/edemaine/lean-mapfolding/blob/a8e094c1c2a65634d0bfc2f6332c916cdc3f1342/Algorithm.md#four-inferences-for-nenws) an opening specifies the leftmost station. Here only the start (point 0) and the west turn (point 4) face right. Trying just the start would miss the first fold.

| Word | Opening 0 | Opening 4 | Interval test on the original bits |
| --- | --- | --- | --- |
| `NENWS` | Fails | Succeeds | `0111101011111010` accepts at $(8,6)$ |
| `NESWN` | Fails | Fails | `0111001001111111` rejects |

To read the first interval certificate, number the letters of `RNCNCSRSRNRN` from zero. Cut at the reflex corners 8 and 6 in that order, wrapping around. The two intervening strings are `NRNRNCNCS` and `S`. The opening numbers in the other columns refer to points of the strip.

```sh
python3 -B two-row/checks/cubic.py 0111101011111010 0111001001111111
```

## Independent finite checks

| Test | Range | What was compared |
| --- | --- | --- |
| [Lean on raw bits](two-row/checks/compare_lean.py) | All 131,071 strings through length 16 | Both Lean executables agreed with direct order enumeration. All 56,173 malformed lengths were rejected. |
| [Word program](two-row/checks/compare_ram.py) | 8 inputs, from the empty string to NENWS | Check the word width, instruction count and physical verdict. |
| [Bit order](two-row/checks/compare_formats.py) | 14,637 maps in heights 1 to 4 | Both conversions agree with an independent enumeration of edges. |
| [Framing](two-row/checks/compare_frames.py) | 71,507 commands | Include all 16,383 strings of length at most 13 and every single-bit change to the ENWS code. |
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

Independent Codex readers reconstructed the two directions, the normalization proof, the corner cancellations and the cost count. They caught a greedy first-piece choice in a development parser, the need to prove linearity for entire exterior subtrees, and the empty-gap case of reconstruction. The corrected code includes the ENEN regression. Separate reviews checked the raw bits, widths, rank and machine definitions against the theorem statements. The flat arrays, word instruction counts and representation changes added later were checked by the kernel and separate executable tests. These were bounded independent AI readings. They do not represent journal peer review or an endorsement by the people credited for the earlier algorithms.
