# Lean 4 verification scope

[Balance.lean](Balance.lean) uses Lean 4.19.0 and Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. With the pinned toolchain installed, run

```sh
lake update
lake exe cache get
lake build
```

The file constructs the calls and the path expectations recursively at arbitrary capacity. An index $i$ counts the future draws at a visit with $i+1$ draws available. The array $a$ supplies transition probabilities and $s$ supplies the secant probabilities. All arguments concern real arrays, so the interlacing used for inequalities is simply $0\le s_{ij}\le a_{ij}\le1$ and $a_{i+1,j}\le s_{ij}$. On applying the results to a finite horizon, entries beyond it can be set to zero.

| Declaration in `Prophet58.Mesh` | Mathematical content |
| --- | --- |
| `signed_local`, `sum_identity`, `signed_balance` | A potential and telescoping over all paths give the signed sum of (3.2). |
| `jump_step`, `jump_nonneg` | Interlacing gives nonnegative differences of adjacent calls. |
| `reverse_local`, `rate_step` | The cell identity behind (3.6) and its monotonicity implication hold. |
| `positive_balance`, `correction_nonneg` | The signed sum has a decomposition with nonnegative terms. |
| `keep_end`, `end_correction`, `both_ends`, `strict_end` | The bound retains the last visit and a positive root term, giving the strict array inequality of Corollary 3.2. |

Here `online` is $S$. The recursive `offset` sums $(a_{ij}-k/n)T_{ij}$ over visits and adds the unused terminal slots. Equation (3.5) of the [paper](../comparison.pdf) identifies this expression with $I+C$. This identification uses the coverage and contact proof in the paper. The formal development does not prove the probability model, calibration, the asymptotic estimates, the integer certificates or the main theorems end to end. Each theorem has a `#print axioms` check. There are no proof placeholders, custom axioms or additional problem-specific postulates.
