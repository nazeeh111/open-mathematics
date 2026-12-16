# Lean formalization

A clean rebuild with Lean 4.19.0 passed on 16 December 2026 and reported only `propext` and `Quot.sound` as axiom dependencies. This rebuild was run on the author's infrastructure, so it isn't a third-party check.

Build the formalization with Lean 4.19.0 from this directory. Elan selects the pinned version from `lean-toolchain`.

```sh
lean RelationAlgebra6165.lean
```

The theorem `RA6165.smaller_than_27` exhibits a representation on a base of 21 points. The formalization is designed to check the complete cycle table for every ordered pair of vertices and every ordered pair of input atoms. It also checks that the coloring assigns identity exactly on the diagonal, is symmetric, and uses all four atoms. The general theorem `RA6165.representation_of_valid` lifts these facts to preservation of the Boolean operations, identity, converse, and composition for all subsets of atoms and proves injectivity.

The source table uses diversity atoms `a`, `b`, and `c`. The proof uses colors `2`, `1`, and `3` respectively, so the forbidden cycle `cbb` is encoded as `113` and its permutations. [Atkins, Table 1](https://arxiv.org/html/2605.14190v1#S1.T1)

Lean reports `propext` and `Quot.sound` as the theorem's only axiom dependencies (confirmed by the 16 December 2026 clean rebuild; not a third-party check). The finite checks use `decide`.
