# Lean formalization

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
and the separate derived-series obstruction are outside the formalization.

Check with Lean 4.19.0 from this directory:

```sh
lean ClassSupport.lean
```
