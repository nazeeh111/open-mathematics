# Lean formalization

`Problem20_55.lean` states the existence question as
`CharacterTables.Problem20_55 : Prop`. It quantifies over finite groups, uses
Mathlib's derived series to specify the exact lengths 2 and 4, and compares
the ordinary complex character tables entry by entry under row and column
bijections. The rows are isomorphism classes of simple finite-dimensional
complex representations. The columns are conjugacy classes. The entry is
the character trace, and Lean checks independence of both representatives.
The definition states the question without asserting either answer.

`ClassSupport.lean` proves that conjugacy-class multiplication support and the
identity class determine which lower central series terms are trivial. The
series starts at index zero for the whole group, so index (n) represents the
usual term (gamma_{n+1}).

For a conjugacy class (K), the support of (KK^{-1}) consists exactly of the
classes of element commutators ([a,g]) with (a in K) and (g in G). The
proof then transports the closure of those generators in normal subgroups
and iterates to obtain the lower central series. The inverse of a class is
recovered as the unique class whose product with it has the identity class
in its support.

The theorem takes realizations of class multiplication support as input.
The ordinary character-table formula for class multiplication coefficients
and the separate derived-series obstruction are outside that formalization.

`ShearLift.lean` formalizes the concrete 20-variable binary linear system
in the shear-lift control. The shear and Hall–Witt rows are computed from
polynomial-basis arithmetic modulo (t^4+t+1). Lean checks the
XOR elimination certificate by kernel reduction and proves that the twenty
binary coefficients all vanish. The statement concerns the specified
equations on basis triples.

`MixedLieWeights.lean` proves the abstract degree-four Lie consequences of
the distinct-weight and polarized repeated-weight identities. It works with
Mathlib Lie rings and an additive weight group with no nonzero
element killed by doubling. It assumes zero-weight vanishing and
compatibility of homogeneous weights with brackets. When the homogeneous
elements generate the Lie ring additively, the fourth lower central term
is zero and every pair of commutators brackets to zero. The proof needs additive cancellation of doubling in
the Lie ring, so it also applies in characteristic three. Deriving the two
identities from the group fusion hypothesis remains outside this Lean file.

`LangFusion.lean` proves that the map $n \mapsto c(n)n^{-1}$ is
surjective for a fixed-point-free automorphism $c$ of a finite group. If
$u$ commutes with $c(u)$ and each conjugate of $u$ is realized by an
automorphism commuting with $c$, then the two normal closures of
$u$ and $c(u)$ centralize each other. This formalizes the Lang step in
the binary mixed-order argument.

The Lake project pins Lean 4.19.0 and Mathlib v4.19.0.
Build the Lean files from this directory with an Elan-managed toolchain:

```sh
lake exe cache get Mathlib.Algebra.Group.Conj Mathlib.Algebra.Lie.Nilpotent Mathlib.Data.Complex.Basic Mathlib.GroupTheory.FixedPointFree Mathlib.GroupTheory.Solvable Mathlib.GroupTheory.Subgroup.Centralizer Mathlib.RepresentationTheory.Character
lake build
```

The first command fetches precompiled Mathlib dependencies. The build reports
the axioms used by the problem definition, the shear-lift theorem, the
weight argument, and the Lang fusion argument. The support and shear-lift results can also be checked with Lean 4.19.0 alone:

```sh
lean ClassSupport.lean
lean ShearLift.lean
```

If the native cache executable fails on macOS with a loader error, run the
same cache tool through Lean:

```sh
lake build mathlib/Cache.Main
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get Mathlib.Algebra.Group.Conj Mathlib.Algebra.Lie.Nilpotent Mathlib.Data.Complex.Basic Mathlib.GroupTheory.FixedPointFree Mathlib.GroupTheory.Solvable Mathlib.GroupTheory.Subgroup.Centralizer Mathlib.RepresentationTheory.Character
lake build
```
