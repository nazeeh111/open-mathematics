# Lean verification of the finite deletion step

[Deletion.lean](Deletion.lean) uses Lean 4.19.0 and Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. From this directory use

```sh
lake update
lake exe cache get
lake build
```

The development checks the unmarked fractions and conservation of their expectation, both outcomes in equation (3.6), and the validity of stopping at a history with insufficient unmarked mass. It builds coverage and the assigned comparison recursively on binary trees with arbitrary admissible interior cutoffs and deletion probabilities. The lower bound in Theorem `Prophet58.Deletion.Tree.lower` includes the forced contribution. Two other lemmas check the positive-part identity and the two-point exchange used for rearrangement.

The file does not prove the identification of these data with a beta allocation, the probabilistic limit arguments, the Gaussian tables or the theorem about the original infima. Each principal result prints its axiom dependencies. The checked dependencies were only the standard Lean axioms.
