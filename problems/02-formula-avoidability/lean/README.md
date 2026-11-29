# Lean formalization

Run from this directory with Lean 4.19.0 and its bundled standard library.

```sh
set -e
lean_build=$(mktemp -d)
export LEAN_PATH="$lean_build"
for module in FormulaAvoidability MorphicLimit FactorCover DescentInterface \
    CubeCertificateCore CubeCertificateData CubeObstruction; do
  lean -o "$lean_build/$module.olean" "$module.lean"
done
lean Acceptance.lean
lean AcceptanceDescent.lean
lean AcceptanceCube.lean
```

`CubeCertificateData.lean` takes several minutes to check. The modules print
their theorem dependencies. The outputs use only the standard axioms
`propext`, `Classical.choice`, and `Quot.sound` where required.

## Occurrences and compactness

`FormulaAvoidability.lean` defines each occurrence of `ABCDADC.CDADCBA` with one
shared nonerasing substitution and two independent factor positions. It proves
the shared-middle characterization, the obstruction from a split cube
`(rs)^3r`, its power-exponent consequence for periods `p ≥ 2`, occurrence in
eventually periodic words, and equivalence of infinite binary avoidance with
finite avoidance at every length. It also checks a single shared occurrence
at offsets 4 and 9 in the eighth Narayana iterate under
`0 → 01, 1 → 2, 2 → 0`.

## Constant-triple obstruction

`CubeObstruction.lean` proves that every binary word of length 50 contains
`000`, `111`, or a shared formula occurrence. It also proves that every
infinite binary word avoiding both constant triples contains the formula.
The generated certificate checks every branch and checks each positive leaf
against both fragments under the same substitution. It uses kernel reduction
through `decide`.

Regenerate and compare the certificate with a C++17 compiler.

```sh
c++ -std=c++17 -O3 -Wno-return-type generate_cube_certificate.cpp -o "$lean_build/generate"
"$lean_build/generate" | diff - CubeCertificateData.lean
```

The length-49 word `0010011001011001100110101001001100101100110110100`
has neither constant triple and returns `-1 -1` in the unbounded exact
finite witness search in [candidates/exact.cpp](../candidates/exact.cpp).
The sharpness check is external to Lean.

## B5 morphic descent

- `MorphicLimit.lean` defines the B5 morphism and both codings as growing
  nested prefix sequences. A shared occurrence in a limit exists exactly when
  both fragments occur under the same assignment in a single finite stage.
- `FactorCover.lean` formalizes exact-length source covers for factors of
  nonerasing morphic images. It proves that closure of the finite length-`n`
  factor sets under the B5 morphism covers the entire length-`n` source
  language, and that source covers transfer to both candidate coded languages.
- `DescentInterface.lean` formalizes the shared assignment for patterns with
  variables and literals, freezing a live variable into a literal image,
  strict decrease of total live image length under freezing, and strict
  shortening of a decoded image after a nonempty trim. Its conditional
  avoidance theorem requires that every reachable realization produces
  another reachable realization of strictly smaller rank.

The concrete synchronization, aligned-decoder transition soundness, and
external state table remain outside the Lean proof. The conditional theorem
does not certify avoidance of either coded infinite word.
