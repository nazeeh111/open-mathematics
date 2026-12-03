# Circuit counts before the final contradiction

**Necessary circuit counts.** A counterexample would have at least 103 distinct five-element circuits among its 28 labelled input and output forms. At least 309 unordered pairs of circuits would intersect in two or three labels. These statements apply in every complementary-basis presentation.

Use the symmetrized primal and dual tables W and V from the [order-thirteen argument](../dimension13/README.md). The 5-circuits are exactly the supports of weight-five dual words: there are no shorter nonzero relations, and two independent relations on the same five labels would give a shorter one by cancellation. Each support is represented by four nonzero scalar multiples. A basis is independent, so no circuit is monochromatic. Its two possible splits up to reversal are 1+4 and 2+3. The projective circuit count is therefore (V₁,₄+V₂,₃)/2, using the average of the two orientations.

The certificate uses the split margins, the split MacWilliams identities, and the two column-pair incidence identities for each color. The primal table vanishes on positive total weights through six and at (14,14) under the counterexample assumption. The dual table vanishes on positive total weights through four. For primal profiles use the seven signatures from the preceding proof, which were derived solely from least-dimensionality and apply here. For dual profiles exclude column unions of size at most four by [uniform-restriction descent](geometry.md). Every remaining profile count is between zero and 91, and each free table cell at (i,j) lies between zero and the smaller of its two shell sizes.

With scale s=10³⁵, subtract the supplied integer combination of the equations from s(V₁,₄+V₂,₃). Bound each residual coefficient using the interval just given. The exact lower numerator is 20500436594603408700278688314696925184, greater than 204s. The integer circuit count is consequently at least 103.

For each pair of labels let λ be the number of circuits containing it. The sum of the 378 values of λ is at least 1,030. By convexity on the integers, the sum of binom(λ,2) is at least 274·3+104·1=926. Two distinct circuits cannot intersect in four positions: their union would support two independent relations in six positions. Each pair meeting in two or three labels contributes one or three to this sum. Thus at least 309 pairs meet in two or three labels.

After running the forest and signature steps in the [dimension-thirteen replay](../dimension13/README.md), run the following here with Python 3.11 or later.

```sh
python3 circuit_bound.py ../dimension13/.replay/signatures.json
python3 verify_integer.py
```

The separate integer fixture satisfies the split margins, transform, low-support exclusions, projective divisibility and zero full-support cell. At every pair of subset sizes its primal and dual shortening moments also admit integer submatrix-rank counts. These separate rank distributions need not come from a single matrix. The fixture is evidence about the split relaxation; it does not certify all the column-pair constraints used for the circuit bound.
