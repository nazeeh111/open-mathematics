# Verification of the seven-colour theorem

## The exact claim

[OpenAI’s December 2026 preprint](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-chromatic-number-of-the-Euclidean-plane-is-seven-December-9-2026/paper.pdf) proves that the plane’s unit-distance graph has chromatic number seven. This directory provides the inputs for a local build of [family 158](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/158.md), a specialization of the result and separate checks of some finite calculations.

* The [original Lean statement and proof](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Geometry/PlaneColoring/Erdos508.lean) are in `Erdos508.HadwigerNelsonProblem`. The graph uses all of Euclidean two-space. The edge condition is equality of the distance to 1. The answer definition reduces to 7.
* [Main.lean](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Geometry/PlaneColoring/Main.lean) proves the existence of a monochromatic unit pair for each function to six labels. [The transfer](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Geometry/PlaneColoring/Transfer/StationaryLabelField.lean) has no measurability assumption on that function. [The obstruction](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Geometry/PlaneColoring/StationaryLawObstruction.lean) excludes its stationary law. The [upper bound](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Geometry/PlaneColoring/Seven.lean) is Borel.
* [Resolution.lean](Resolution.lean) combines these named inputs directly and applies the [separate compactness argument](../lean/FiniteWitness.lean). Its finite graph assertion is existential. `finite_marginal_test` uses the algebraic restriction of the transfer to give the [finite marginal inequality](../marginals.md). Neither argument gives a numerical order or a list of coordinates.
* The [comparison target](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/PlaneColoring.lean) contains an intentional placeholder. That file is an input to the separate statement comparator. The solution imports no challenge. The source audit compares the graph definition and theorem text to the challenge and tracks five generated module families and the compiler they import. Lake generates and checks the corresponding proofs.

## Local evidence

| Check | Result |
|---|---|
| Pinned files | All 1,266 files in [the source bundle](family158.zip) matched their Git blob IDs. All 60 entries in [the selected-source manifest](sources.json) matched, including the manuscript files used in the exposition. |
| Standalone formalization | Lean 4.19.0 checked the [local results](local-lean.txt), including the all-points upper bound, compactness, the preliminary weighted bound of 290, the sharp size bound of 420, [the exclusion of all other sizes](../lean/Classification.lean) and [examples at all 22 sizes](../lean/Examples.lean). |
| Classification up to isomorphism | Sections 4–6 of the [paper](../seven.pdf#page=8) give the classification and sharp diameter proofs without computer enumeration. [Python](../checks/census.py) and [JavaScript](../checks/census-audit.mjs) reproduced the counts and both diameters for all 32 types. The Lean classification concerns sizes only. |
| Ribbon SAT proofs | Two CaDiCaL runs reproduced the same input digests and counts. The two propagation checkers accepted [29 shortened derivations](independent/verification.txt). Each rejected four mutations of the first proof. |
| Separate C++ port | The quiet, ribbon and parity programs passed using [the port](independent/solver.cpp). It shares the paper’s solver design. |
| Upstream Lean 4.34.1 | The [local replay](lean-replay.txt) completed all 10,049 Lake jobs. Lean checked `Erdos508.HadwigerNelsonProblem` and the five local statements. All six axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. |
| Constructible coordinates | Lean 4.34.1 also checked the [unit-circle sequence](../compass/verification.txt) in a separate development using an adapted spectral argument. |
| Independent comparison | The [con-leche checker](https://github.com/leanprover/con-leche/tree/442df7edad19516790536bd8b7d495c2ad08b884) accepted a test identity and rejected a changed numeral. The full comparison was stopped while loading modules to release disk space. It gave no verdict on the plane theorem. |
| Upstream computational supplement | The [local replay of the paper’s verification script](paper-replay.txt) reached `OK`. The command trace and results matched the original Linux run. All 30 input digests matched before and after, and `book` matched the expected SHA-256 and length of 10,100,346 bytes. |

The orientation and parent tests in [the examples](../checks/sizes.py) concern directed edges of an auxiliary surface. They cannot establish seven-colourability or its failure for any finite set of plane points. The finite unit-distance bounds in the second paper have their [own reproduction instructions](../README.md#reproduce-the-calculations).

## What is bundled

[family158.zip](family158.zip) contains 834 original Lean modules under `lean/OAI`, the generator source and inputs, Lean build configuration, the comparator statement, and the paper’s computational supplement. OpenAI’s [Apache 2.0 license](LICENSE-OpenAI) accompanies these sources. The ZIP retains the original file bytes. The upstream commit is [`a2bbc6fd79ca59f967fa6599169d1e688ca75185`](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185). [collect.py](collect.py) reconstructs this selection from a matching checkout. Its input can be sparse.

[replay.py](replay.py) verifies the ZIP, reads the 30 checksums shipped with the paper, and inspects the source imports. A fresh `--work` directory receives the original files under `source/` and a build copy under `family158/`. The build copy keeps the plane certificate targets and replaces the dependency list by the pinned Mathlib revision and its eight dependencies. It omits unrelated libraries and their compatibility hooks. No theorem, tactic or generator source is patched. The complete original build instructions are [upstream](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/scripts/plane-coloring/README.md).

## Reproduction

Run these commands from the directory containing this file. The standalone proofs use [Lean and Mathlib 4.19.0](../lean/lakefile.toml). With those dependencies installed, check the theorems and print their axiom dependencies as follows.

~~~sh
(cd ../lean && lake build && lake env lean Acceptance.lean)
~~~

The separate family 158 source audit needs Python 3.11 or later and no network access. An optional checkout comparison uses Git.

~~~sh
python3 -B replay.py
python3 -B replay.py --compare /path/to/openai-math
~~~

For the theorem use a clean, dedicated work directory. The requirements are Lean and Lake from Lean 4.34.1, Python 3.11 or later with LZMA support, Rust 1.91 or later, and a 64-bit Unix-like host. Use Python with assertions enabled. The package manager may fetch dependencies. The first command below creates the sources and the second uses Mathlib’s cache, builds the theorem, and runs the specialization with axiom checks.

~~~sh
python3 -B replay.py --work build
python3 -B replay.py --work build --lean --cache
~~~

Omit `--cache` if compiled dependencies are already available. Budget ample disk space for a fresh run. Our build used about 35 GiB including the temporary toolchains, compiled dependencies and generated certificates. The build defaults to four Lean threads and one certificate worker. To adjust them, set `LEAN_NUM_THREADS` and `OAI_PLANE_COLORING_JOBS`. The final Lean file reports dependencies of the five local statements and of the original theorem. The script accepts only the standard axioms of propositional extensionality, classical choice and quotient soundness.

With [con-leche](https://github.com/leanprover/con-leche) available, add `--comparator` to the Lean command. That step compiles the target with the output library removed from the import path, then runs the verified comparison. It is a separate check.

The local replay used macOS on ARM64 with Python 3.14.7, Rust 1.95.0 and the original `verify.sh`. The default audit compares the saved trace and its results with the upstream `verification.log`. To repeat the computation without Lean, the authors recommend Linux x86-64 with Bash, Python 3.12 and Rust 1.95. The script uses a temporary copy since the authors’ programs write binary files. Success requires exit code zero, a final `OK`, unchanged input digests and the expected SHA-256 of the file `book`.

~~~sh
python3 -B replay.py --work build --paper
~~~

## Shortened ribbon certificates

A ribbon is a chain of reciprocal boundary arcs. The ordinary propositional tests exclude certain changes of comparison sign along such chains. To check the saved proofs without a SAT solver, use Python. Add `--both` to run the second checker with a C++17 compiler. The negative tests use a genuine five-cycle instance.

~~~sh
python3 -B independent/verify_ribbon.py --both
python3 -B independent/negative.py
~~~

For each instance the program constructs the clauses using the two pinned upstream Python files. It matches the SHA-256 of the resulting DIMACS text against [runs.jsonl](independent/runs.jsonl). The Python checker takes the clause arrays directly. The C++ checker parses the DIMACS text. To check a derived clause, assume its literals false. Follow its earlier clause numbers, forcing a literal when it is the only possibility until a contradiction is obtained. The last derived clause is empty. The checkers have separate parsers and propagation logic. They share the formula generator and cannot check the mathematical reduction to these formulae.

The original runs contained 4,131,994 input clauses and 3,618,932 additions. [prune.py](independent/prune.py) follows the reasons for the last contradiction backwards, drops unused additions and renumbers the survivors. The [compressed proofs](independent/ribbon-proofs.zip) retain 597,852 additions. The two checkers agreed on 4,033,029 propagation steps. Their [transcript](independent/verification.txt) gives the per-instance counts.

To regenerate the larger traces use CaDiCaL 2.2.1 on the executable search path. Use a fresh destination for each archive. Later versions can derive different valid proofs.

~~~sh
python3 -B replay.py --work build
mkdir build/raw
python3 -B independent/ribbon_check.py build/source/preprints/The-chromatic-number-of-the-Euclidean-plane-is-seven-December-9-2026/build/verification --keep build/raw
python3 -B independent/prune.py build/raw build/recomputed.zip
python3 -B independent/verify_ribbon.py --both --proofs build/recomputed.zip
~~~

For the separate [C++17 implementation](independent/alternate.py) use `python3 -B independent/alternate.py unit ribbon pre`. Other supported stages are `sixfold`, `lady` and `score`. This port covers the Python queries to the solver. The native Rust band computation is part of the original verification script.
