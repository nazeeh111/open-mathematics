# What Lean verifies

Run [ContractedStars.lean](ContractedStars.lean) directly with Lean 4.19.0 and its standard library.

```sh
lean -t0 -s 40000 -j1 -DwarningAsError=true ContractedStars.lean
```

A state consists of the two bits indicating whether the pivot and current end belong to the selected set. A short step creates one triangle. A long step creates three triangles. The penalty counts triangles with other than one selected corner, and rungs with both ends selected. For an independent set it is the number of missed strip triangles. The convention for inconsistent list lengths is a positive penalty.

| Theorem | Kernel-checked statement |
| --- | --- |
| `uniqueStep` | Zero local loss forces the next pair of bits. |
| `zeroImpliesSurvival` | By induction on an arbitrary rule list, a zero penalty gives no conflict at any rung in the forced process. |
| `noStage` | Every starting state produces a conflict within the eight columns, in either order of the two rows. |
| `oneMiss` | Each stage has penalty at least one. |
| `exampleCloses` | The sixteen-column example is locally independent and ends in its initial all-zero state. |
| `twoMisses` | This example has penalty two. |

Four reports are axiom-free. The two others, `zeroImpliesSurvival` and `oneMiss`, use propositional extensionality and quotient soundness. There are no admitted proofs, problem-specific axioms, imports from outside Lean or native decision calls. [audit.py](audit.py) compares the marks in the last two proofs with the words in the paper.

The counts of full bands and their assembly in the sphere use the written construction. The Lean module does not formalize the graph separator argument, the Tutte path input, the spatial geometric operations, the larger contact enumeration or the Hamiltonian path certificates.
