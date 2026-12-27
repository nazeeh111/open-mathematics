# Lean proofs for the two-layer obstruction

Use Lean 4.19.0 with its standard library and Python 3.10 or newer. From the problem directory or the root of the [separate proof archive](../../boundaries-lean.zip), run

~~~sh
python3 -B boundaries/lean/replay.py
~~~

The optional `--lean` argument accepts a path to the compiler. The replay builds in a new temporary directory, checks the intended statements and their axiom reports, and requires Lean to reject a deliberately shifted boundary. It regenerates the two example proofs from their layer lists and input quadruples and compares them byte for byte with the supplied proofs. Lean checks both proofs, including execution of each listed input. There is no solver dependency.

* [Boundary.lean](Boundary.lean) models a layer as an involution with fixed points. The lower wire takes the minimum. The local theorem says that two layers solving a square must compare its changing positions in the first layer or use its boundary in the second.
* [Paths.lean](Paths.lean) proves the soundness of implications from conflicts and from consecutive boundaries. Opposite paths between a literal and its negation rule out every pair of layers.
* [Obstruction.lean](Obstruction.lean) gives a separate argument on fourteen words. It applies after any number of layers avoiding adjacent comparisons and the two pairs $(1,4)$ and $(14,17)$ in one-based numbering.
* [Certified.lean](Certified.lean) and the concrete proofs [Marked.lean](Marked.lean) and [Eighteen.lean](Eighteen.lean) use zero-based wire positions, with the first wire in the low bit. A fixed prefix is a list of individual comparisons in layer order. The hypotheses quantify over all binary inputs and arbitrary final matchings. The definitions of the prefixes are visible in the two proof files. [The generator](emit.py) checks disjointness within each input row and emits the implications. Lean checks the comparisons, zero counts and paths independently.
* [Acceptance.lean](Acceptance.lean) restates the principal interfaces. The only logical dependencies accepted in the axiom reports are `propext`, `Classical.choice` and `Quot.sound`.

The translation from each text file to a flat list, the matching checks on these fixed rows, the general existence and size bounds for certificates, and the minimality of fourteen words are outside the formal proof. Neither example classifies the unrestricted depth of sorting eighteen keys.
