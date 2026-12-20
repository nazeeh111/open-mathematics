# Lean 4 coverage

These files use Lean 4.36.0 and its standard library. They cover parts of the proof, including the obstruction from a contraction onto the Petersen graph. No admission, extra axiom or native evaluation rule is used.

* [Petersen](Petersen.lean) treats an arbitrary assignment of the fifteen edge colours. At a cubic vertex, two different colours force the third. Starting from the five outer edges and one inner edge determines all remaining colours if a proper colouring exists. Lean checks all six free choices by finite reduction in the kernel and proves that every valid colouring would occur in this test.
* [Ports](Ports.lean) proves existence of proper extensions of all 18 boundary words in the paper. The constraints are the incidence triples of the four displayed graphs, in surviving vertex order. The separate Python reader also derives these triples from the graph and the deletions and checks coverage under all colour permutations.
* [Bags](Bags.lean) sums conservation over lists of vertices and cancels internal incidences. The final theorem excludes a four-flow on ten bags with precisely the indicated Petersen boundary triples. The hypothesis for a bag is that its incident colours can be reordered into the boundary list and two copies of the list of internal colours, and each vertex sum is zero.
* [Forced](Forced.lean) checks the parity equation for a split, the colour symmetry and linear factorization in the forced-star theorem, and the parity and size inequalities. The dimension argument uses hypotheses describing simultaneous extension, evaluation on capped sides, and the small-side result.
* [Critical](Critical.lean) proves the four-translate count, the escape from three forbidden choices, uniqueness of a bad shift on a group, the scalar correction for an independent representative and the deletion-rank inequality.
* [Budget](Budget.lean) verifies the numerical steps in the degree and order estimates. They include the 101 bound for zero projected rank with a large group, the probability comparisons, the reduction to rank one in the positive-rank case, its six-odd-vertex conclusion, and the orders in the Petersen arrangement and odd-triple corollary. The structural estimates appear as explicit inputs. In the rank-one case `d` denotes the host degree, `other` the sum of degrees outside the host and the six or more counted vertices, and `extra` its excess over four per such vertex.

The formalization does not derive the full graph-theoretic reductions, the earlier matching and separating-triples results, the block structure, or all the incidence and dimension estimates used as hypotheses. The statements in the paper about arbitrary graphs rely on the mathematical proofs and cited inputs.

## Replay

From this folder in the repository or in `anc/flows/lean` in the archive, run

```sh
sh verify.sh
```

It builds in a new directory, with warnings treated as errors, prints the assumptions of the 58 theorems in [Inspect](Inspect.lean) and runs `leanchecker` on each of the seven modules.

For a second kernel check, put compatible `leanexport` and `nanoda_bin` executables in the search path. Use the build path printed by the command above.

```sh
python3 -B recheck.py BUILD
```

This exports the theorems and their dependencies. The only permitted axioms are the standard `propext`, `Classical.choice` and `Quot.sound`. The list must agree with Inspect. To resume a partial replay, pass the remaining module names after BUILD.
