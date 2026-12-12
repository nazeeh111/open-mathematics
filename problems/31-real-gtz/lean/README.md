# Lean 4 verification

This project checks parts of the computer-assisted proof in [Selecting three rows from six in a real isometry](../paper.pdf). It uses Lean 4 and mathlib v4.19.0. The [manifest](lake-manifest.json) pins mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

## Build

From this directory, on a new checkout with the pinned Lean toolchain, run

```sh
lake exe cache get
lake build GTZ GTZ.Reindex
lake env lean -DwarningAsError=true Acceptance.lean
```

The first command fetches mathlib's build cache. The [downstream checks](Acceptance.lean) apply the exported results to independently written types and print their axiom dependencies. A matrix with a single nonzero row $(2,1,0)$ tests that the local factor 5 cannot be replaced by 4. The reported dependencies for the assembled implication are the standard `propext`, `Classical.choice` and `Quot.sound`. All finite certificate proofs use kernel reduction.

## Coverage

* [Spectral](GTZ/Spectral.lean) proves a three-dimensional Cayley–Hamilton identity and a sum-of-squares certificate. With $K=5I-C^{\mathsf T}C$ and $e_2$ the second elementary coefficient, the identity is

$$
e_2(K) x^{\mathsf T} K x =
(\operatorname{tr} K-5)\|Kx\|^2 + \|CKx\|^2 + \det(K)\|x\|^2.
$$

* [Minors](GTZ/Minors.lean) derives the score test and its necessary disjunction for the selected block and its complement. The implication for a counterexample covers singular blocks. A split is a bijection from two copies of three labels to six labels. This encodes a selection of three distinct rows with an ordered complement.
* [Normalize](GTZ/Normalize.lean) proves existence of an invertible maximum-volume block, the graph representation of a counterexample and the pullback of the score certificate. [Reindex](GTZ/Reindex.lean) checks the twenty labels, the order and multiplicity of all 180 single exchanges, and their relation to the matrix of score coefficients.
* [Dual](GTZ/Dual.lean) proves the multiplier argument and [Weights](GTZ/Weights.lean) checks the 64 one-sided integer certificates for Lemma 3.1 and the three null-vector identities. The bound needed is 11, so the kernel checks that threshold directly. The sharper individual constants in the paper are reproduced separately by [local.py](../local.py).
* [Rigidity](GTZ/Rigidity.lean) and [Local](GTZ/Local.lean) prove that the small coordinates vanish. For the two small cofactors involving small entries, the formal argument uses off-diagonal row expansions. The other hypotheses and conclusion agree with Proposition 3.2 up to the final sign classification.
* [Intervals](GTZ/Intervals.lean) proves enclosure rules for products, the two alternatives, their slack, inverse images of squared intervals and closed splits.

The theorem `GTZ.force_model` in [GTZ.lean](GTZ.lean) applies these certificates to the three canonical regions. The theorem `GTZ.bound_of_cover` is **conditional** on the geometric covering statement `GTZ.Cover`. The finite tree is checked separately by [cover.cpp](../cover.cpp). There is no claim that the full theorem or the classification up to signs has been proved in the Lean kernel.
