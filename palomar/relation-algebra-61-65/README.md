# Palomar submission: relation algebra on fewer than 27 points

Comparator project for `RA6165.smaller_than_27`.

The Challenge states a representation of the 4-atom composition table written
there, on some carrier with strictly fewer than 27 points. The proof builds a
21-point colouring and checks the table by `decide`. It does not identify the
table with Atkins' algebra \(61_{65}\).

Build from this directory, with Lean `v4.37.0`:

```sh
lake build
lake comparator
```

`lake comparator` reads `comparator.json` and checks the solution against the
Challenge, allowing only `propext`, `Quot.sound`, and `Classical.choice`.
