# Two asymmetric variants of the capped mirror

Start with the fixed three-row, 30-column capped mirror. Number columns and cells from zero and use bottom-to-top layer order. At marked column `j`, read `q_j = [A_j < C_j]`. The left triple is `(q_6,q_7,q_10)` and the right triple is `(q_23,q_22,q_19)`. A modification reverses the three mountain–valley labels on unit creases incident to one top-row cell, including its transverse crease.

| Modified cell | Flipped edges in row-major cell IDs | Exact relation | Exclusion clauses |
| --- | --- | --- | ---: |
| `A_19` | `(18,19), (19,20), (19,49)` | `(x,y,z) → (x,y,0)` for all left inputs except `111` | 240,556 |
| `A_21` | `(20,21), (21,22), (21,51)` | Equal left and right triples from `000` through `101` | 240,555 |

The [verifier](asymmetric_capped.py) rebuilds the labels and uses 4,005 Boolean comparisons, one for every unordered pair of cells. Two clauses per triple forbid the two directed triangles. A tournament is transitive exactly when it has no directed triangle, so the remaining assignments define strict total orders. Unit clauses enforce the crease directions. Two clauses for each same-page crease pair forbid both alternations.

For each displayed pair, CaDiCaL supplies a complete comparison assignment. The verifier recovers a permutation, compares it against every assigned comparison, and directly checks the hinge directions, nonalternation, and readouts. For exclusion it appends one blocking clause per displayed readout pair. An UNSAT certificate for that formula excludes all remaining pairs at once. When given a checker, the verifier obtains binary LRAT and requires successful replay with Lean's proved checker.

The [Lean witness file](lean/AsymmetricCapped.lean) independently checks the modified label strings, the 13 explicit positive stacks, and their readouts. The generated exclusion CNFs are checked by runtime replay using the [LRAT checker](lean/CheckGuardLRAT.lean).

## Replay

Run these commands from the problem directory after making Lean 4.19 and CaDiCaL available. The bundled CaDiCaL is discovered automatically when installed alongside the other problem toolchain. Pass `--solver` to choose another executable.

```sh
mkdir -p lean/.build
lean -c lean/.build/check-guard-lrat.c lean/CheckGuardLRAT.lean
leanc -O3 -o lean/.build/check-guard-lrat lean/.build/check-guard-lrat.c
python3 asymmetric_capped.py --lrat-checker lean/.build/check-guard-lrat \
  --certificate-dir lean/.build/asymmetric-capped
lean lean/AsymmetricCapped.lean
```

On macOS, use `leanc -O3 -Wl,-no_data_const` if the bundled linker produces an executable whose `__DATA_CONST` segment lacks its read-only flag. Use `--variant reset` or `--variant filter` to run a single fixture. With `--certificate-dir`, the two result directories hold the excluded-case DIMACS, its proof, and JSON records of the checked positive witness orders.
