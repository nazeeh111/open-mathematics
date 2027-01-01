# Formal scope of the pentagonal transfer

[Pentagonal transfer](PentagonalTransfer.lean) uses Lean 4.19.0 with only the standard library. Run

```sh
lean -t0 -s 40000 -j1 -DwarningAsError=true PentagonalTransfer.lean
```

The code labels a route by its ordered list of side pairs. The lists `five` and `four` are the twenty and eight nonempty planar requests in cyclic order. The operation `images` explicitly relabels edges and contracts through the one or two new triangles. It rejects internal ends of degree one and closed components. Its index names the first of the two adjacent sides, so it is one less, modulo five, than the intervening site's index in the article.

* `pre_correct` and `allPre_correct` identify meeting preimage demands with meeting the output demands.
* `final_check`, `next_check` and `stability_check` are finite reductions by the Lean kernel. They verify the 25 initial demands, the closure to 30 after one extra step and the invariance of the latter list. `counts` checks the two list lengths.
* `stable` performs list induction and `exact_criterion` proves the two-way implication. Every valid sequence of adjacent two-sector operations followed by a final triangle gives all eight requests if and only if the input table meets the thirty demands.

All eight axiom reports are confined to propositional extensionality and quotient soundness. The count theorem uses no axioms. There are no proof omissions, new axioms or calls to native decision procedures.

The interpretation of the lists as the complete planar matching families, the decomposition of a given disk, the geometry, the count of minimal tables and the examples are separate written proofs or executable tests. The module makes no assertion that all pentagonal disks supply the input demands.
