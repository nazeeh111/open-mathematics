# Lean 4 components of the three-choice comparison

[Charge.lean](Charge.lean) uses Lean 4.19.0 with Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. To reproduce from this directory, use

```sh
lake update
lake exe cache get
lake build
```

The nine results in namespace `Prophet58.Three` correspond to the following steps of the [preprint](../three.pdf).

| Lemmas | Scope |
| --- | --- |
| `coordinate`, `forced` | The two possible updates of the changed state in (3.5) and the sign of the forced-boundary correction |
| `beta_coefficient`, `beta_product` | The polynomial comparison in Lemma 3.1 and multiplication by $1-x$ |
| `expected_positive` | Conditional expected positive part of the centered jump |
| `mixture`, `crossed` | The convex combination inequality and the fraction of a step that can cross a knot |
| `paid_shift` | Moving a slot difference to the shifted coordinate |
| `margin` | The strict numerical margin for $h\le1/9000$ |

Each lemma has an axiom report. The checks used only `propext`, `Classical.choice` and `Quot.sound`. The [earlier deletion development](../../growing-budgets/lean/) proves additional local policy and coverage identities. The representation of the infimum by a policy with beta labels, the full probabilistic argument, the certificates and the all-horizon result remain written and computational mathematics.
