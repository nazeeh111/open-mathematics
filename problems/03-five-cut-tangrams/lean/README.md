# Direct five-cut obstruction in Lean

The proof follows the direct Ochem–Pierron cut-and-rearrange definition.
`CutWitness w k` supplies nonempty contiguous pieces of `w`, at most `k + 1`
pieces, and a multiplicity-preserving permutation into two groups whose
concatenations are equal and nonempty.

Run with Lean 4.19.0:

```sh
python3 generate_witnesses.py
python3 generate_tree.py
mkdir -p build
nstack-extra lean -o build/Cuts.olean Cuts.lean
LEAN_PATH=build nstack-extra lean -o build/Witnesses.olean Witnesses.lean
LEAN_PATH=build nstack-extra lean -o build/Tree.olean Tree.lean
LEAN_PATH=build nstack-extra lean Acceptance.lean
```

`Witnesses.lean` checks all 955 concrete witnesses from
`../lower/obstructions.tsv` by ordinary kernel reduction (`decide`).
`Tree.lean` contains 4045 survivor-node lemmas. Each lemma works over an
arbitrary alphabet covered by four named letters. At a branch introducing
an unused letter, parameter swapping identifies the next canonical node.
Thus the generators and their normalization computations are outside the
trusted base: Lean independently checks every branch, permutation, cut,
and invocation of a child theorem.

`Acceptance.lean` states the finite obstruction at length 32 for `Fin 4`,
and its consequence that no infinite four-letter word avoids tangrams with
at most five cuts. `#print axioms` audits the resulting theorem.

No `sorry`, `native_decide`, external search axioms, or imported mathematical
pattern characterization is used. The standard Lean axioms may occur.

## Elementary source for the morphism

These modules prove that every alphabet of size at least 17 supports an infinite
word whose equal length-(t) factors start at distance at least (10t).
`SourceDistance.lean` states the `Fin 20` instance in the indexed form used by
the morphism. The [counting proof](../entropy/README.md) explains the injection
checked by Lean.

```sh
mkdir -p build
nstack-extra lean -o build/Source.olean Source.lean
LEAN_PATH=build nstack-extra lean -o build/SourceCount.olean SourceCount.lean
LEAN_PATH=build nstack-extra lean -o build/Upper.olean Upper.lean
LEAN_PATH=build nstack-extra lean -o build/SourceDistance.olean SourceDistance.lean
```

Verification completed November 29, 2026: both full generated modules and
`Acceptance.lean` checked successfully. The final lower-bound theorems use
only `propext`, `Classical.choice`, and `Quot.sound`.

`LocalCheck.lean` provides the upper-bound local rejection interface:
`pairedSearch_reject` turns a false Boolean exact-cover search result into
absence of `Upper.PairedFactor`. Candidate completeness and search
completeness are proved generically. Its unrestricted enumeration is a
reference checker; large concrete workloads may require certified pruning.

## Infinite upper proof and the local computation

The 17-word concrete decoder has width 19. With the established source existence theorem, `Window17Acceptance.five_letter_upper` (in namespace `Tangrams.ConcreteWindow17`) requires just the finite local condition for the 17-word codebook. That condition was verified in C++. The preprint also proves the upper bound with eleven words and the classical eleven-letter source theorem.

With the earlier modules in `build`, run from this directory:

```sh
for m in Refinement Window17Data Window17 WindowAlphabet Window17Acceptance; do
  LEAN_PATH=build nstack-extra lean -o "build/$m.olean" "$m.lean" || exit 1
done
```

Standard Lean 4.19.0 installed through elan can replace `nstack-extra lean` with `lean` in every command.
