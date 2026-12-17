# Verification record for the separating-triples paper

**Scope.** The finite statements include the ordinary order bound of 30 and the signed bound of 28 under the respective connectivity hypotheses. The unbounded statements have extra hypotheses. There is no claimed answer to the unrestricted existence question.

[Manuscript](../paper.pdf) · [Source archive](../arxiv.tar.gz) · [Replay commands](README.md) · [Earlier inputs](../../checks/record.md) · [Formal coverage](../lean/README.md)

## Finite evidence

The data in [coverage.txt](coverage.txt) are the totals and digests checked against 229 blocks. Each block of words was read by [replay.cpp](replay.cpp) separately from the finder [tri.cpp](tri.cpp). The full comparison used the completed local blocks and their checked replay receipts. A new run with the same digests can be made with the [complete command](README.md#complete-run). The large word files are regenerated locally. The archive includes the word files through order 11 and the underlying quartic catalogue through 15.

| Quantity over orders 6 to 15 | Count |
| --- | ---: |
| All simple quartic isomorphism classes, including disconnected graphs | 906,456 |
| Eligible 4-vertex-connected atoms with triangles | 782,692 |
| Choices of a triangle in these representatives | 3,954,672 |
| Odd switching classes over these choices | 15,269,781,040 |
| Transition words read | 342,198,387 |

The proof of input coverage is in Section 4. For each order, the orbit sizes of distinct canonical graphs sum to the number of labelled graphs from an independent recurrence on degree sequences. The reader applies its own cut and vertex tests and lists all triangles. After deletion of a triangle and normalization on a spanning tree there are exactly $2^{n-3}$ odd switching classes. The reader checks all of them.

Every visit of a simple cycle pairs two incident edges. Four incident edges admit exactly three pairings, so a digit at each internal vertex encodes every possible partition into paths and cycles, with the terminals split into ends. The reader takes equivalence classes of edges under the specified pairs and checks degrees within each class, terminal incidences, intersection conditions and weights. It rejects a class with a repeated internal vertex. There is no bound on the number of cycles. The triangle test requires positive offers for every signing. It never infers impossibility from an unsuccessful search.

* On the [small signed sides](small.txt), direct path and residual-cycle enumeration agreed with a second enumeration using all local transition words. This includes 44,032 switching classes at 43 selected nine-vertex interiors. The seven exceptional classes at size five have the alternative offers in Lemma 5.2.
* The [order-18 test](forest-counts.txt) checked 2,071 subcubic representatives by labelled counts, 18,045 contact diagrams and 414,589 forest witnesses. It evaluated the required conditions at all 18,409,616 even parity vectors over these diagrams, including the listed exceptions.
* The four-port reader for the extended test checked 22, 41, 226 and 1,035 records at shore sizes 9 through 12. For the larger six-port cases the [completion check](extra-counts.txt) leaves 1,615 and 15,326 tight cores at sizes 12 and 13. The exceptional attachments have separate constructions. These counts are for reduced graphs.
* The [four-contact test](marks.py) compared the lists of edge partitions from both procedures over all six pairs and checked all 64 switching classes. The [85-vertex check](colours.py) read all 170 edges and 20 simple even cycles grouped into three colours.
* The auxiliary verification included the numerical residual lists, the local tables and the polynomial examples. In a clean directory the compact run with `--regenerate` rebuilt the auxiliary results and the triangle samples. The final page break left all ancillaries unchanged. A subsequent edit removed one trailing blank line in `costs.py`. The syntax trees were identical, that test passed again and the final rebuild produced a byte-identical PDF.
* Negative controls included omitted and duplicate graphs, missing, extra and invalid words, a damaged path, missing poles, a deleted subcubic representative and an invalid forest. The checkers rejected the damaged inputs.

The order bound also uses [the earlier proofs and checks](https://github.com/nazeeh111/open-mathematics/tree/a22bb0c7f7170118d4a0e9976a86eefee90e29dc/problems/37-even-cycle-decompositions), including the signed atom and smoothing results. Their data and replay scope are recorded there.

## Formal checks and release

Lean 4.36.0 compiled 22 modules, including the three shared ones and the audit, with warnings treated as errors. `leanchecker` replayed each module. The 36 audited claims use no admissions or added axioms. Any reported axioms were among `propext`, `Classical.choice` and `Quot.sound`. The signed series algebra needed none. Nanoda checked the following exports and their dependencies, with the permitted axiom list restricted to the same three.

| Export | Audited claims | Declarations checked, including dependencies |
| --- | ---: | ---: |
| Five | 11 | 1,514 |
| Cumulant | 17 | 3,276 |
| Return | 4 | 1,885 |
| Series | 4 | 179 |

The export counts overlap. The graph-level results include the nonzero integer criterion for every even signing and the four-colouring count criterion for a quartic incidence system. The [coverage statement](../lean/README.md) separates the proved implications from the structural, counting and realization arguments in the text. In particular, Lean does not certify Theorems 17.4 and 21.1 end to end.

The source archive has 114 members including a digest manifest covering the other 113 files. The builder compared the uncompressed bytes to the source inputs and ran pdfLaTeX three times from the extracted files. The final log contained no warnings, missing characters, overfull or underfull boxes. All 102 rendered pages were inspected. The file hashes are

```text
383aa35adfd9419fdfaeb431bf5fa7c203e96ad9e9c62886be48c77fefc1af8d  paper.pdf
74970ca28ef6fd22f31742b0dd611e1167796f37d324aa30ecab8cd4f3c89751  arxiv.tar.gz
e4eeb091ecd6fbec17b590254b9edf43d4a8432ef056a7227232f9b3763758f5  checks/coverage.txt
```

## Credit and limits

[Markström](https://doi.org/10.1016/j.disc.2011.12.007) posed the question. [Diko and Mazák](https://arxiv.org/html/2611.41240v1#S7) give the earlier exclusion through 20. The earlier paper in this directory's parent gives the bound through 26. The quartic input catalogue was generated with nauty and checked by the labelled counts.

Nazeeh Abdul-Hadi selected the problem and directed the investigation. OpenAI Codex developed the proofs, searches, checkers, Lean files and manuscript. Additional Codex reviews in fresh contexts tested the separate mathematical steps, supplied verification programs and suggested simplifications, including the parity argument in Section 24 and the infinite family distinguishing the integer and modulo-three tests. The scope of these reviews varied by section. The checks are part of this investigation. No outside peer review is claimed.
