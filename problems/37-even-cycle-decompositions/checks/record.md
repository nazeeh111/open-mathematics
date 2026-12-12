# Verification record

The statement under test is the existence question in [Diko and Mazák, section 7, Question 4](https://arxiv.org/html/2611.41240v1#S7). [Markström](https://doi.org/10.1016/j.disc.2011.12.007) asks about a graph of unrestricted order. The finite theorem gives an exclusion through order 26 under the weaker requirement of 4-edge-connectivity. The intervals below refer to the reduced problems in that proof.

## Completed checks

The large replay was performed in parts. The [single entry point](verify.sh) is provided for fresh verification. Its [instructions](verification.md) describe the formats, input generation, bounds and rejection controls. The full order-17 input can be regenerated, so the repository need not contain 2.16 GB of raw graph6. All other input files for the readers are included.

| Computation | Evidence used in the proof |
| --- | --- |
| [Quartic catalogue](data/mass.txt) and [atom tests](data/coverage.txt) | Complete labelled masses through 15, with 848,323 simple atoms selected. The certificates include 8,835,099 explicit transition words on 15,351 atoms. The only original graph using repairs is the order-five complete graph. |
| [Order 16](data/strong.txt) | 8,037,796 distinct classes. The labelled count is 155,243,722,248,524,067,795. The independent forest and parity-matrix test covered 8,013,035 representatives. The remaining cases have cut or explicit witnesses. |
| [Order 17](data/odd.txt) | 86,223,660 distinct classes. The labelled count is 28,797,220,460,586,826,422,720. There were 83,965,569 single-set proofs, 2,202,719 combined proofs, 54,909 cut witnesses and 463 direct proofs with 31,649 transition words. |
| [Six-terminal selection](data/sides.txt) and [parity profiles](data/ports.txt) | 2,139,256 selected cores of orders 8 through 15, with all 32,088,840 pairing tests passed. The paper handles orders 6 and 7. |
| [Two distinguished vertices](data/junction.txt) | 83,328 assignments through 11 other vertices and 749,952 transition words. |
| [Completions without an induced hexagon](nohex-replay.cpp) | 18,824 labelled completions over orders 16 through 23. The final order contributes 13,761. Counts include isomorphic repetitions. |
| [Exceptional assemblies at order 19](data/apex.txt) | 133,008 keys, each traced under both signings. The reader independently constructs and compares the interior classes. |
| [Small routing table](arms.py) | 21 routes from the typeset table. The checker recovers the residual even cycles and tests the terminal action by permutation. |
| [Two-layer example](data/example.json) | 85 vertices and 170 edges. The reader made 3,656 connectivity and 13,855 flow tests. It verified 13 simple even cycles using all edges. This example separates two properties and is decomposable. |

For the two strong-decomposability stages the global duplicate check used sorted canonical codes from verified runs. The order-17 replay used 871 disjoint batches in [22 input streams](data/order17.txt). For every batch we linked the graph bytes, proof bytes and native sorted records by SHA-256, compared the decompressed files with the ordered successful proofs and checked the merged orbit sum. A separate recurrence using a minimum positive degree for the first label gave the same order-17 mass. The verification of order 23 without an induced hexagon included all 56 retained roots from 81 initial types, including roots with empty output.

The atom, core and two-distinguished-vertex checks were completed by separate search and replay implementations. The recorded integration test used the small mode and rejection controls. The later additions for the exceptional assemblies, the routing table and the final order-17 streams were checked separately. The formal modules passed Lean 4.36.0 with warnings treated as errors and replay by `leanchecker`. Nanoda checked the three exports with 181, 914 and 945 declarations respectively, with no errors. The exports can share dependencies. See [formal coverage](../lean/README.md).

## Scope and credit

Nazeeh Abdul-Hadi selected the question, directed the investigation and required separate verification and formal checks. OpenAI Codex developed the proof, search, replays, Lean modules and manuscript. Independent Codex reviews examined the reductions, rank estimates, case divisions and certificate readers. In particular the reviews identified the need for a single simple cycle through two mixed attachment vertices and the empty-group case in the order-25 girth argument. Both are addressed in the proofs. The separate implementations and reviews do not constitute external peer review.

Diko and Mazák supplied the earlier bound of 20 and the context for the four-terminal reductions. Heo's signed example, reported by [Huynh, Oum and Verdian-Rizi](https://arxiv.org/abs/1211.1868v4), was a control for the exploratory search. The paper identifies the other results used, including Lovász's linear matroid matching theorem. Its section on the two-layer example invokes the cycle double cover theorem. That section is independent of the finite bound.

No program reports a counterexample. The certificate readers need positive witnesses for all required cases. In particular there is no inference from failure to find a partition with a bounded number of cycles, or from a residual instance left by a sufficient test.
