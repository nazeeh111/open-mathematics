# Lean check for four-point edge pairings

`EdgePairing.lean` proves that four distinct residues modulo an odd integer
with a perfect pairing of their six unoriented edge distances lie in one coset
of the subgroup killed by seven. In particular, seven divides the modulus.
The statement uses integer representatives. Each matching pair equates
the differences up to sign modulo the modulus.

The proof considers the 15 perfect matchings on the six labeled edges and
both sign choices for the three pairs. An integer linear combination of their
three modular equalities produces a difference killed by one or by two in
each contradictory case. For the eight remaining cases, it proves that
all differences to the first point are killed by seven. Distinctness and
oddness rule out the contradictory cases. The integer identities are checked by
Lean's `omega` tactic. Bézout identities handle cancellation by two and by
seven.

The entry point takes a perfect pairing of the six edges as a premise.
The preceding step from even multiplicities of signed differences to the
existence of that pairing and the subsequent signal identities are paper
arguments.
`Acceptance.lean` checks the argument for arbitrary representatives and
modulus and verifies that the example with residues 0, 1, 2, and 4 at modulus
seven has a pairing. It also checks that divisibility of $2^n-1$ by seven
forces divisibility of $n$ by three.

Run from this directory with Lean 4.19.0.

```sh
build_dir=$(mktemp -d)
lean -o "$build_dir/EdgePairing.olean" EdgePairing.lean
LEAN_PATH="$build_dir" lean Acceptance.lean
```
