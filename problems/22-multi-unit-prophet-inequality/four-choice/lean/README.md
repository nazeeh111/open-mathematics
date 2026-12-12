# Lean 4 verification scope

[Charge.lean](Charge.lean) uses Lean 4.19.0 and Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Run from this directory in an environment with the pinned toolchain available.

```sh
lake update
lake exe cache get
lake build
```

The namespace `Prophet58.Four` covers the following steps in the [paper](../four.pdf).

| Lemmas | What is proved |
| --- | --- |
| `signed` | The positive part of the signed posterior agrees with the capped update, for both decisions |
| `coordinate`, `forced` | The displacement on selection, the mean displacement and the forced boundary estimate in (3.7)–(3.9) |
| `beta_constant`, `beta_linear`, `beta_bound` | Both rational coefficients in (3.3), multiplication by $1-x$ and the nonnegative quadratic envelope |
| `penalty` | The bound on the slope contribution of the selection displacement in (4.4) |
| `polynomial` | The two algebraic identities for the binomial correction in Lemma 5.3 |
| `margin` | The strict numerical margins in Sections 4 and 5 for $h\le1/1800$ |

The nine declarations were checked with warnings treated as errors. Their axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. No problem-specific axiom or `sorry` is used. The proof of the label representation, the policy coupling, the analytic estimates and numerical certificates, and the all-horizon conclusion have no end-to-end Lean proof here.
