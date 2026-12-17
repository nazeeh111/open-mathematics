# Formal coverage

The modules use Lean 4.36.0 and its standard library. Run them from this directory with Python 3.10 or later.

```sh
sh verify.sh
```

The script checks the codebook, recompiles each module with warnings treated as errors, displays the axiom dependencies of the main theorems and replays the declarations with `leanchecker`. To repeat the independent kernel check, put `leanexport` and `nanoda_bin` on the path and run

```sh
sh verify.sh --nanoda
```

The JSON files list the exported statements and restrict the permitted axioms. Set `KEEP_CHECKS=1` to retain the temporary files. [Audit.lean](Audit.lean) restates the interfaces and prints the dependencies. The four-port proofs use no axioms. The other exports use at most Lean's `propext`, `Quot.sound` and `Classical.choice`. There are no admissions, native evaluation axioms or project axioms.

## What the theorems say

| Module | Checked implication | Input still required |
| --- | --- | --- |
| [Passages](Passages.lean) | `Passages.series`, `lift`, `closure` and `splice` propagate the four-port parity and disjointness rules and give compatible closing choices. | The meanings of offers as paths and of the local tests as operations on graphs are proved in the paper. |
| [Linear](Linear.lean) | `Quartic.System.layers` and `decomposition` turn surjectivity at a list of vertices and a representation of the sign functional on that list into two balanced layers and a partition into support-minimal nonempty even edge sets. | Surjectivity and the representation are mathematical hypotheses. |
| [Cycles](Cycles.lean) | `simple` proves that every such minimal set is connected and each used vertex has degree two. `simpleDecomposition` partitions the entire edge set into balanced simple cycles. | A finite edge list and a graph with four distinct slots at each vertex and two distinct endpoints per edge. Parallel edges are allowed. |
| [Duality](Duality.lean) | `liftOrthogonal` and `orthogonal` identify the local coordinate image with its alternating orthogonal complement. `twoLayerCriterion` proves both directions of the disjoint span criterion. `disjointDecomposition` gives a partition into balanced simple cycles from disjoint representations. | The graph hypotheses and an enumeration of the vertices without repetition. The converse assumes additivity on the even edge sets. |
| [Six](Six.lean) | `Six.preserve`, `validSequence` and `close` prove that every sequence of the indicated moves on a coherent six-port profile retains an offer shared with any coherent core. | The definitions start from 16 coherent masks and two reindexing maps in [Tables](Tables.lean). The paper interprets the codes and proves that physical routing operations implement the moves. |

In the graph modules an edge vector is a Boolean function on distinguishable edges. An even vector has even local parity at every vertex. A cycle is nonempty, connected by shared incidences and of degree zero or two at every vertex. A cycle partition is built from individual cycles of sign zero by disjoint unions. The two-layer statement uses vanishing of the sign sum on every even subset in either layer. For edge signs this is equivalent to vanishing on every simple cycle in either layer, by decomposing even edge sets.

[The table generator](tables.py) builds the encoding of 60 offers and compares the generated Lean source with the tracked dictionary. The Lean kernel checks all 273 transitions on 91 states and all 1,456 final meetings, using `decide +kernel` on finite Boolean tests. A wrong witness column cannot prove the stated implications.

These results cover parts of the structural arguments. The matroid matching theorem, structural estimates, graph reductions, exhaustive generation and numerical certificate replays are outside this formalization. The order bound and the general question are not theorems of this Lean development.
