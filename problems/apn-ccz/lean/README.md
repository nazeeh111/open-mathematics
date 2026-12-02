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
