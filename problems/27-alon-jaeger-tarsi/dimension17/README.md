# Order seventeen over the five-element field

**Every invertible matrix of order seventeen over F₅ admits a nowhere-zero input with nowhere-zero output.** This also follows for all eligible extension fields by Alon–Tarsi, and for larger primes by Yu. Section 11 of the [paper](../nowhere-zero.pdf) gives the argument over F₅.

In the list of coordinate forms and matrix rows, the two disjoint bases give a length-34 evaluation code. A failure has no full-weight evaluation. A circuit of size five is the support of exactly four minimum-weight dual words.

| Hypothetical failure | Required five-circuits | Maximum from pair incidences |
| --- | ---: | ---: |
| One additional form in rank 14 | 77 | 40 |
| Two surplus labels in rank 12, with sparse proper subspaces | 90 | 65 |
| Matrix of order 17 | 86 | 56 |

The first bound uses a 14+15 split with a single multiplier vector for all eleven possible weights of the relation on the larger side. The second uses an ordinary weight inequality. A compressed list of rank ten has at most one circuit of size at most four. Consequently each pair in the original rank-twelve list can occur in at most two five-circuits.

The first two exclusions suffice to rule out an evaluation of weight nine in a matrix failure. A separate ten-point calculation handles the dense rank-seven subspace in this step. The symmetric 17+17 split then gives

$$
10^{30}(V_{1,4}+V_{2,3}) \ge 170031433148585931125038208760320.
$$

Here the sum counts each five-circuit twice after averaging orientations. Since 86 circuits would need at least 860 distinct unordered pairs and only 561 are available, a failure is impossible.

## Reproduction

Run `python3 -I -B replay.py` and `python3 -I -B audit.py` in this directory. The independent calculation obtains the margins by counting syndromes and counts plane partitions with a graph on the collinear triples. The [Lean source](../lean/Next.lean) checks three numerical propositions. The [verification record](../verification.md) describes the full replay and its scope.
