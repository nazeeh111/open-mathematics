# Lean verification of the forest transfer rules

The four files below were checked in Lean 4.19.0 with the standard library.
All proofs use kernel reduction or ordinary proof terms. They use no
external decision procedure, problem-specific axiom or unfinished proof.
The axiom reports list at most propositional extensionality, classical
choice and quotient soundness. Classical choice occurs only in the
five-representative theorem of ForestPeriod.lean.

## Replay

Run in a scratch copy of the directory. The compiled interface belongs
in this scratch copy and is unnecessary in the source distribution.

```sh
lean -t0 -s 40000 -j1 -DwarningAsError=true ForestPeriod.lean
lean -t0 -s 40000 -j1 -DwarningAsError=true -o ForestContexts.olean ForestContexts.lean
LEAN_PATH=. lean -t0 -s 40000 -j1 -DwarningAsError=true ForestWide.lean
LEAN_PATH=. lean -t0 -s 40000 -j1 -DwarningAsError=true ForestMix.lean
```

In these runs the four files used about 137 seconds of user CPU time
in total. Wall time depends on scheduling. The code reports the axiom
dependencies of 32 statements, including the four final results.

## What the formalization proves

A table records supported partial matchings, with the same port order
as in the paper. The code computes contractions at identified ports,
rejecting unpaired internal ends and closed components. A demand is a
list of route indices. A table meets it if the table provides at least
one listed route. The requirement at a state is the conjunction of its
demands. The certificates tell the kernel which earlier demand to use
to supply a later one. They are finite data checked by the proofs.

* `ForestPeriod.lean` proves the product identities in both directions,
  arbitrary expansion of a protected triple, periodicity of a side
  starting with a leaf, and the five short representatives. It includes
  the arithmetic giving representatives of lengths 6 through 8 for
  longer sides.
* `ForestContexts.lean` uses a second argument for the stability of a
  safe child. There are 199 demands at the center. All 203 listed
  safe tables meet them. Extending either side one station at a time,
  bridging and closing correspond to 22 transitions of 10 states.
  The proof checks 2,304 demand implications on 1,000 state demands,
  along with the matching contractions used by those implications.
  A layer around a child must contribute at least one leaf when used
  as another child and at least two leaves at the root.
  `ForestContexts.forestContexts` proves that any finite sequence
  of such layers beginning at a table containing one listed safe
  table gives all twenty root matchings. The proof does not require
  that the number of layers or leaves be bounded.
* `ForestWide.lean` forms a wide station from the twenty five-port
  matchings and one triangle. It verifies its 32 advertised six-port
  matchings. With only ordinary leaves around this station, the theorem
  `child` obtains the central demands after bridging when there are at
  least two leaves. The theorem `fullRoot` obtains all root matchings
  when there are at least three.
* `ForestMix.lean` calls child stations and wide stations heavy. Its
  row zero is the wide station and the other 229 rows are the minimal
  child tables. The table at each heavy station must contain one of
  these rows, and each station may use a different row. The proof
  handles arbitrary words with at least two heavy stations, requiring
  a single column between successive ordinary leaves and permitting
  either choice of column elsewhere. A six-state invariant uses
  795 demands and a transposed bit representation to check all 230
  choices of a new heavy station. The proofs verify the transposition
  and the contractions for adjoining stations. The theorems
  `fullRoot` and `branch` give all twenty root matchings and the
  central demands after bridging. The theorem `continueBranch`
  includes every further nested single-child continuation.

## Boundaries of the proof

The formal statements quantify over matching tables. The printed
arguments and computer checks still establish which tables the actual
pieces supply. Lean does not enumerate the 825-table family or certify
its minimality, classify all parents of a deficient table, prove the
physical geometry of blocked sides, validate the single- and
double-omission searches, or identify a boundary triangulation with
the grammar. The connection between tables and path covers by
positive tetrahedra, the choice of cone apex and the full statement
about polytopes remain mathematical proofs.

Compare the two lists of routes, the 203 safe masks, the 229 minimal
child masks and the wide mask to the regenerated finite computation
when replaying the companion programs.
