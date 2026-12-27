# Standard-library dependencies of the avoidability index

The project checker verifies the local proof over Lean's standard library.
This supplementary check rebuilds the part already present in that initial
environment. It uses the same Lean 4.19.0 kernel.

The [theorem list](roots.txt) has 4 entries. Following their types
and proof bodies, including inductive families and constructors, reached
5,205 distinct declarations including the named theorems. Of these,
2,524 belonged to the initial environment and 2,681 lay outside it.
The latter belong to the scope of the project replay. This count only covers
dependencies of the listed theorems. The project can check additional material.

[StdReplay.lean](StdReplay.lean) compares each selected library declaration
with its copy in the proof environment, then verifies that the selected set
is closed under dependencies. It rejects unsafe and partial dependencies.
The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
Starting with an empty environment, it replays the library declarations in
module order and compares them with the inputs again. No project declaration
is added to this empty environment.

## Repeat the checks

Start in the sibling `lean` directory with Lean 4.19.0 on the path.
Run the project verification and keep the resulting object directory.

```sh
sh check-index.sh paired
```

Use the absolute path printed after `Object directory` as `build` below.
Run from this directory using the same compiler.

```sh
build=/absolute/path/to/the/object/directory
set -- $(cat roots.txt)
LEAN_PATH="$build" LEAN_NUM_THREADS=1 lean -j1 -s 524288 -DwarningAsError=true \
  --run StdReplay.lean 02 AcceptanceIndex "$@"
```

The [transcript](replay.txt) and [exit record](checked.json) describe the
supplementary check. The [input record](inputs.json) binds the source files,
compiler objects, requested theorems and verifier to that run. File digests
in [the toolchain record](toolchain.json) cover the compiler, Init and Std
modules, selected Lean modules and shared libraries used for this check.
The digests use SHA-256. Compiled objects can differ across platforms.
