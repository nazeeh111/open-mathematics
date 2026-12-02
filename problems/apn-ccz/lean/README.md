# Lean verification

Use Lean 4.19.0 with its bundled standard library. In this directory run

```sh
lean Coordinates.lean
lean Four.lean
```

`APNCoordinates.criterion` says that an injectively parameterized set of pairs is the full graph of a bijection exactly when both coordinates are bijective. For an invertible affine map of the plane, compose it with the original graph parametrization to obtain such a pair. The lemma applies independently of how the map mixes the two coordinates. Its axiom report lists only `Classical.choice`.

`APNFour.noPermutation` proves the known dimension-two case in a concrete polynomial basis for the four-element field. Encode the constant coefficient in bit zero and the coefficient of $t$ in bit one, with $t^2=t+1$. In this representation addition is XOR, multiplication is the shift-and-reduce operation in `mul`, the inverse of a nonzero element is its square, and the absolute trace is the sum of the element and its square. The finite evaluation in `values` covers all three nonzero parameters.

Every affine plane automorphism preserves the sum of three points, since its translation occurs three times in characteristic two. The theorem quantifies over all injective maps with that identity. The four graph points in the displayed basis have second coordinates $0,1,1,1$. Their images on a bijective graph would use each field element once in each coordinate, making the fourth image the sum of the first three. Injectivity then gives a contradiction on the original graph. The axiom report lists `propext` and `Quot.sound`.

The formal base case uses the concrete bit model. An explicit Lean isomorphism with mathlib's abstract `GaloisField 2 2` and a proof of the positive-even-dimension conjecture remain open in these files.

## Projection rank

`RankCap.lean` uses mathlib v4.19.0 at commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. From a mathlib project run `lake env lean /absolute/path/to/RankCap.lean`. Both axiom reports list only `propext`, `Classical.choice`, and `Quot.sound`.

`APNRank.fiberInjection` proves that if a map on a finite set hits every distinct required label and there are as many labels as inputs, then the map is injective. The map may start with an arbitrary ambient codomain. Apply this to the normal map on all points of the projected input space, assigning zero normal to zero and including the zero label.

`APNRank.rankCap` deduces the exponent bound $2d \le n$ for a subgroup of size $2^d$ inside an additive group of size $2^n$. It uses an additive endomorphism fixing only zero and an invariant label map injective on the subgroup. The proof constructs the injection $(p,q) \mapsto p+\mathrm{rot}(q)$. For the application, rotation is multiplication by a nontrivial cube root of unity. The [projection argument](../README.md#1-what-an-arbitrary-affine-equivalence-would-imply) supplies the Walsh and polar-form hypotheses mathematically. Their verification for the trace family remains outside this Lean module.

## Zz-Crypt's dimension-26 proof

Zz-Crypt published a standalone Lean proof on 2026-11-30 at 18:32 UTC. The theorem `APNProjection.bellini_26` quantifies over every nonzero parameter in mathlib's `GaloisField 2 26` and every bijection. Its CCZ definition quantifies over all affine equivalences of the full input-output space. The proof deduces it from `APNProjection.no_large_projection_26`. The pinned source contains 67,207 bytes and has SHA-256 `1fc0e78159f893de95b9c14c1473ec21479aef79fbe10fb0b3425e922ee078b6`. The author's public Gist index on 2026-12-02 contained this one file. [Gist revision](https://gist.github.com/Zz-Crypt/f3586899c9b3ec1a8c6c4b4b2b5f4c05/a256be7d1e9b3842b3e0d4cbe748184f26a1e64a) · [Author’s public Gists](https://api.github.com/users/Zz-Crypt/gists)

Use the following commands with Lean 4.33.1. Set `script` to the absolute path of `replay-prior-26.sh` in this directory. The script verifies hashes of the proof and the registered statement, removes the statement's unproved conjecture, compiles the remaining definitions under the original import name, and audits the two prior theorems. The formal-conjectures manifest pins mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
git clone https://github.com/google-deepmind/formal-conjectures.git
cd formal-conjectures
git checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get Mathlib
sh "$script" "$PWD/replay-26"
```

## Exponent bound in arbitrary odd half-dimension

Lean 4.19.0 with mathlib at the revision above for `RankCap.lean` also verified `APNMoment.shifted_weight` in [MomentWeight.lean](MomentWeight.lean). For arbitrary odd $m\ge5$ and $1\le i\le m-3$, the shifted exponent used in the Moore determinant proof has at most $m-2$ binary digits equal to one. The theorem uses mathlib's `Nat.bitIndices` and the axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`. From that mathlib project run `lake env lean /absolute/path/to/MomentWeight.lean`. The universal formalization still needs the field-moment and determinant argument, the full Walsh non-lifting argument, and a formal bridge to the known dimension cases.

The [2026-12-02 replay transcript](prior-26-replay.txt) records both axiom lists from the successful run. Each theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`. This replay verifies the exact dimension-26 specialization. It provides no all-dimensions kernel certificate.
