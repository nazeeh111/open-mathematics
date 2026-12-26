# Palomar submission: 2n−2 state avoidance

Comparator project for `StateAvoidance.Counterexample.conjectureFalse` and
`StateAvoidance.Counterexample.avoidanceLowerBound`.

The Challenge defines one binary automaton with 20,481 states and states two
theorems: the 2n−2 single-state avoidance conjecture is false, and every word
avoiding the quiescent state of this automaton has length at least 43,531.
There is no claim about length 45,863 or about 210 shortest words.

Build from this directory, with Lean `v4.37.0`:

```sh
lake build
lake comparator
```
