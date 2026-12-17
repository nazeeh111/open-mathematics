# Verification record

The results in [Removing balanced cycles from quartic graphs](../paper.pdf) are partial. None of the graphs in Section 9 is a counterexample to the [original question](https://arxiv.org/html/2611.41240v1#S7). Each has a verified construction of a partition. The exclusion concerns only the six-cycle designated in that section.

## Checks on the construction

The program reading the LaTeX recovered all 32 edges of the contracted description exactly once. The five expanded cycles have lengths 16, 20, 14, 6 and 26. Their sum is 82. The unused graph has 4p−12 edges per column, all degrees even, and is bipartite. The separate graph reader verified each full partition and every deletion of up to two vertices.

| Prime | Order | Edges | Cycles in the supplied partition | Order after suppression |
| ---: | ---: | ---: | ---: | ---: |
| 13 | 141 | 282 | 25 | 135 |
| 17 | 181 | 362 | 40 | 175 |
| 23 | 241 | 482 | 55 | 235 |

The cut and degree tests, independence of the two readers, and completeness of the projection are described in [the replay guide](README.md). The projected graph has five alternating simple cycles, all of length four. Both exact cover and a separate enumeration of the 32 permitted transition systems exclude an alternating partition. With one column permitted to pair edges in the same pentagon, the obstruction disappears. The argument for every prime is mathematical.

For the ten-vertex signed example, two methods agreed on all 407 labelled simple cycles, 201 balanced. The exact-cover search used 137 residual edge sets including the initial state. The second method checked all 1,048,576 edge sets including the empty set and all 59,049 transition systems. It found no partition. This graph has parallel edges and arbitrary binary weights.

## Other finite tests

* The independent flow tests used 4,296 labelled loopless multigraphs with orders 2, 3, 4 and 5 and respective multiplicity bounds 12, 6, 3 and 2. The equivalence passed 23,639,008 weighted cases. Both prescribed path weights had disjoint companions in all 69,032 relevant pair and weight cases. The atom conclusion passed 1,218,527,232 eligible labelled weight assignments through order eight with fixed terminal labels.
* Checks on 71 atoms and two further graphs through order ten covered 1,198,336 rooted assignments modulo switching, 47,862,416 instances of the protected-set hypotheses, and 3,076,460 shortest cycle, root and weighting combinations for atoms without negative twins. All 36 distinct two-chord choices in that test had the indicated six-edge cut.
* The small-order search returned a square in every one of 82,841 eligible cases on orders 8 through 15. The separate reader replayed every word. Four altered inputs were rejected. The short clean-extraction run also recomputed the catalogue mass and regenerated the words through order nine. The shared catalogue and its verification are described in [the earlier study](../../separators/verification.tex). These checks are independent of the analytic argument for small orders.
* The scope test on 16 vertices confirms the need to justify the negative-twin condition for a large protected set. The proof uses minimum degree at least two after deletion of that set.

## Formal checks and build

The twelve Lean 4.36.0 modules compiled with warnings treated as errors. All were replayed with `leanchecker`. The ten original modules were checked in an extracted archive and the two added projection modules in a clean output directory. Sources were compared with the release. Nanoda independently accepted the dependencies of the 32 exported claims. The five checks covered 1,945, 1,608, 1,627, 1,872 and 1,666 declarations respectively, with shared dependencies between exports. There are no admissions or user axioms. See [exact formal scope](../lean/README.md). The manuscript contains the graph-level proof.

The archive was read back and the extracted source compiled with pdfLaTeX. The PDF has 26 pages. The rendered pages were reviewed individually. The final two pages were checked again after moving the acknowledgements to the last page. The earlier 24 page renderings matched byte for byte.

| File | SHA-256 |
| --- | --- |
| [PDF](../paper.pdf) | `bb17892275bbbbe9418ff2c750f511ca44d7c8851b49c912a89c6bfca85498bf` |
| [Source archive](../arxiv.tar.gz) | `8007055f6d1a4d91a0ce2c38cccbf5c9baf4141f1cdb6d78dfb0ff8a36629fb9` |
| [Order 141](prime13.json) | `26aca57f8ce475e73b6ee5f7bc1b34267a80a387eb5507cc0041b553bcfe2236` |
| [Square witnesses](endcycles.txt.gz) | `92813043df39fa727da72fa22ebb93f0c7ea386ea65396ec2fc0bd6e4f4d6192` |

## Sources and contributions

Markström posed the problem in [Even cycle decompositions of 4-regular graphs and line graphs](https://doi.org/10.1016/j.disc.2011.12.007). Diko and Mazák record it as [Question 4 and give a paired reduction at a four-clique](https://arxiv.org/html/2611.41240v1#S7). The obstruction on two pentagons comes from [Fleischner, Genest and Jackson](https://doi.org/10.1002/jgt.20262). The paper also cites the [flow theorem](https://doi.org/10.4153/CJM-1956-045-5) and the [usage of removable cycle for vertex connectivity](https://doi.org/10.1002/jgt.10082).

Nazeeh Abdul-Hadi chose the problem and directed the investigation. OpenAI Codex developed the arguments, implementation, formal proofs and manuscript. Fresh-context Codex reviews checked the arguments independently, supplied the exclusion of a third chord, repaired two counts in the square proof, identified the protected-set issue, and checked the family and the integrated theorem. These were internal checks. No external peer review or arXiv submission is claimed.
