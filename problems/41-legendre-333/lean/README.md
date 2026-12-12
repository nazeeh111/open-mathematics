# Lean coverage

Lean 4.19.0 with Mathlib v4.19.0. The dependency manifest pins Mathlib
to `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

From this directory, with the matching toolchain installed, run

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Check.lean
```

The direct compiler check used matching prebuilt dependencies. Each
source was compiled with warnings as errors, and a separate client loaded
the resulting modules. See the [axiom report](../evidence/lean-axioms.txt).

| Module | Statements checked by the kernel |
|---|---|
| [Legendre](Legendre.lean) | The unrestricted predicate `IsPair`, the statement `Exists333`, preservation of sums, the compression identity for finite abelian groups, exact length-111 alphabet and correlations, and the first-moment recentering identity. Also excludes common literal invariance under 16 at length 111 and under 127 at length 333. |
| [Counts](Counts.lean) | Each negative support has size 166 and the full lag equations are equivalent to combined directed difference counts of 165, given the signs and sums. |
| [Kernel](Kernel.lean) | No first sign row invariant under multiplication by 112 can have a partner. Its partner's multiplier group is unrestricted. |
| [Jacobi](Jacobi.lean) | The two integer identities for the 18 weights and the exact 512-mask test for period three. |
| [Check](Check.lean) | A downstream application of compression and the axiom queries. |

The only dependencies reported for the queried proofs are the standard
kernel principles `propext`, `Classical.choice` and `Quot.sound`, or a
subset of these. The finite tests use kernel reduction.

`Exists333` is a definition. Neither it nor its negation is proved.
The algebraic number theory, exhaustive searches, lattice and sign
certificates, and the group classification in the manuscript remain
outside the formalization. The common-order-nine theorem in Lean has a
symmetry hypothesis on **both** projected rows. The separate one-row
result is proved in the manuscript.
