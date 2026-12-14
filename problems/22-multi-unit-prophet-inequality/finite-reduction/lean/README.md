# Lean 4 verification scope

[Split.lean](Split.lean) is pinned to Lean 4.19.0 and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. With that Lean toolchain installed, run

```sh
lake update
lake exe cache get
lake build
lake env lean Acceptance.lean
```

The type `Policy` represents the binary decision tree. At a visit, `a` is the conditional probability of selection and `v,z` are the split data. In the [paper](../transfer.pdf), the two posterior values are $Mv$ and $z=(M-1)v^{M/(M-1)}$. The tree functions accept arbitrary split data for the algebra. The `legal` predicate checks the decision probabilities. The separate `compatible` predicate records the mass equation and the feasibility bounds. The coverage inequality needs only legality.

| Results in `Prophet58.Split` | Scope |
| --- | --- |
| `min_add`, `combine`, `rows`, `posterior`, `clipped` | Layer comparison, mass conservation and the clipped case |
| `selection`, `rejection`, `martingale` | Both increments and their conditional mean |
| `mix_mono`, `balance`, `coverage`, `transfer` | Recursive coverage with the correction on every finite tree and the resulting scalar inequality |
| `dual`, `mixed`, `cubic`, `interpolation` | The signed dual correction, two moment identities and the inequality for the interpolated derivative |

[Acceptance.lean](Acceptance.lean) checks the two tree results at their intended types in a separate import and proves that doubling the correction fails for a single forced leaf. Each named result has an axiom report. There are no proof placeholders or problem-specific axioms.

The formal `target` is the upper estimate after splitting and integrating a layer. The proof that it covers the scaled prophet, the origins of the labels and compatible split data, the distribution-level infimum, the analytic estimates and the numerical certificates are outside this formalization. The main theorem is a mathematical proof with exact computations.
