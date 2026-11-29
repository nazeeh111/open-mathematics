# Lean formalization

`StateAvoidance.Conjecture` states the 2n − 2 conjecture for complete,
strongly connected, synchronizing finite deterministic automata.
Completeness is built into the transition function's type.

`avoidFromTwo` proves that any two states can simultaneously avoid a target
in at most n letters. A synchronizing word followed by a path to a
different state gives an avoiding suffix. On a shortest such suffix, each
proper prefix leaves an image of the form {q, x}, where q is the target.
No image can repeat, since the intervening letters could then be removed.
There are n possibilities for x, including q itself.

`rankTwoLetter` proves the conjectured bound when one letter has image of
size at most two. Apply that letter and then the suffix above to get at most
n + 1 ≤ 2n − 2 letters for n ≥ 3. For n = 2, apply the two-state lemma to the
full state set and omit the initial letter.

`RankThreePairs.lean` verifies the pair arguments used in the rank-three
proof. `pairExtremalFiber` shows that a shortest pair-avoiding word of length n
forces every letter that moves q to send all other states to q.
`avoidFromTwoOfRankAtLeastThree` derives the improved bound n − 1 when every
letter has rank at least three. At equality in that improved bound,
`commonPairFiber` identifies the common exceptional state t. Each letter
that moves q sends all states outside {q, t} to q, and sends q and t to
distinct states away from q. The formal verification covers these pair
arguments. The rest of the rank-three proof is in
[the mathematical write-up](../rank-three.md).

`A5.lean` checks the known five-state sharp example from
[the reference rows](../search/results.txt). The reset word `abaababbaba`
sends all states to 0, and explicit words from 0 reach each state. The
word `abaabbba` avoids 0 in eight letters. Lean's kernel checks that each
of the 255 binary words of length at most seven still hits 0 from some
state. An induction shows that the enumeration includes every such word.

Check with the pinned Lean 4.19.0 toolchain.

```sh
lake build StateAvoidance
lake env lean Acceptance.lean
lake env lean AcceptanceRankThreePairs.lean
lake env lean AcceptanceA5.lean
```

The acceptance files state the signatures independently using the word
action, then guard the reported axiom lists. The checked theorems use only
`propext`, `Classical.choice`, and `Quot.sound`.
