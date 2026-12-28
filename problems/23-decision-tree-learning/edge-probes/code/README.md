# Replay the finite checks

The [paper](../probes.pdf) gives an asymptotic reduction. These programs test particular claims and a small, fully expanded interaction. They use Python 3.10 or later and the standard library. From this directory run

```sh
python3 -BO independent.py
python3 -BO replay.py
```

The first command needs only [the checker](independent.py) and [the saved example](example.json.gz). It reads the trees directly and imports none of the generators. The second reconstructs the example, compares the entire decompressed dialogue and both trees, runs the other tests and checks [the recorded results](certificates.json). The commands leave the files unchanged. To regenerate the example and ledger from the programs use `python3 -B replay.py --write`. A failed comparison raises an exception even when Python assertions are disabled.

## Checks for the illustrated papers

Run the following commands here. They use the saved sources and have no third-party dependencies.

~~~sh
python3 -BO figures.py
python3 -BO erasure.py
python3 -BO uniform.py
python3 -BO half.py
python3 -BO grid512.py
python3 -BO weighted.py
python3 -BO compress.py
~~~

* [Illustrations](figures.py) checks the printed data and independent computations behind the graph insertions, editing and pivot examples, pair weights, three-bit recovery paths, adversary transcript, four-bit table and cost comparisons. Qualitative diagrams are read with their proofs.
* [Missing value](erasure.py) checks the strategy, opposing rule, depth witnesses, and a composed ordinary tree. See [the small examples](../erasure.md).
* [Uniform inputs](uniform.py) computes exact minima over all 531,441 partial assignments of the twelve-bit function. For each restriction, either stop or try every possible next bit and optimize both children. Summing over all completions keeps every comparison integral. The two optimizations evaluate exact computation and cost minus a reward for prediction. The script also checks the manuscript’s table and scan, encodes and decodes all cell indices at the first two levels and tests the composition counterexample on every input for one to three extra parity bits. It compares the result with [uniform.json](uniform.json). Use the option `--write` only to regenerate the record.

### Checking what happens at half

[The proof guide](../uniform.md) distinguishes the probes used to give one label from the requests used to recover a missing label. Each command below compares its result with the adjacent JSON file. The optional flag `--write` replaces that file.

| Check | What is varied | What would fail |
| --- | --- | --- |
| [The block scan](half.py) | All 65,536 patterns between the first two rows for $h=4$, both starting bits and every address. Also 14,641 representative patterns on four blocks for $h=12$, and 220 uneven layouts. | The test counts each actual probe, including one causing an early stop. It compares with the result computed from the complete lists of hit colors. All three possible exceptions occur in [Figure 5](../uniform.pdf#page=21). |
| [Missing-value recovery](half.json) | All 166 depth-at-most-two rules on four bits. The 72 ties yield 576 legal elimination paths. The same program checks 36,864 cases of the sampling identity. | An incorrect answer or a path over seven requests fails. The first two probes and the final two positions must each have the exact law of two draws without replacement. |
| [Comparing certificates](half.py) | All 4,096 inputs to the first table, all 65,536 pairs of two-word addresses and 75 deeper comparisons. | A search must reach all its actual pins. The example in [Figure 6](../uniform.pdf#page=22) deliberately supplies no last word. Trying to read it would fail. |
| [A 17-bit target](grid512.py) | Every nonzero difference of two eight-coordinate vectors over the four-element field, four materialized masks and a graph with 65,537 edges between the first two rows. | Each competing index must have a present edge in its mask. Only index one is exceptional. The 34-leaf tree is evaluated on all 131,072 inputs against this formula. Direct oracle calls at selected inputs attain 229,376 probes counting repeated reads. |
| [A weighted list](weighted.py) | A six-by-six grid, 324 cliques with three distinct weights, all 540 edge marginals and both missing bits. | Ignoring the weights gives a wrong answer in both cases. With weights the vote ties. Comparisons between unions of cliques recover the answer in 636 requests per case, each accessing at most 18 edge indicators. |
| [Building the list](compress.py) | Successive rows for $h=2,3,4$ with exact integer linear dependence tests. | Check every edge weight after every deletion, along with the determinant bound. For $h=4$, 26 steps leave 96 choices. Removing one more choice without reweighting must fail. |

The [full theorem for graph probes](../../barrier/lean/ThresholdAcceptance.lean) quantifies over all grid sizes beyond a threshold. The scripts here check the calculations and concrete algorithms at the stated finite sizes.

## An example one can follow

Take two graph rows, each with columns 0 and 1. The four possible edges are numbered $2a+b$ for the choices $(a,b)$. The example has exactly edge 2, so the only solution is $(1,0)$. The learner knows the four possible locations. It can learn whether one edge is present by asking the oracle for a label on a suitable input. It chooses which edge to try next from the previous answer. It repeats every question to the same oracle.

There are 16,384 input bits. The target uses the first 21, including a fresh sign bit. It flips the sign on disjoint patterns selected by missing edges. The returned tree is deliberately larger and slightly inaccurate. It flips the *correct* output when the next 13 bits are zero and nine further bits have odd parity. This happens with probability $2^{-13}/2=1/16{,}384$.

| Quantity | Exact tree | Returned tree |
| --- | ---: | ---: |
| Leaves | 124 | 65,100 |
| Maximum path length | 14 | 36 |
| Errors on the 43 counted bits | 0 | 536,870,912 |
| Uniform error on all 16,384 bits | 0 | $1/16{,}384$ |

The target has a tree within the declared bound $s=16{,}384$. The returned tree exceeds $s$ and meets the accuracy bound at equality. This is permitted by weak properness. The checker computes mistakes by intersecting each leaf with the disjoint patterns. Each free assignment to the 16,341 unused bits has the same contribution, so they cancel from the fraction. Every leaf in these two saved trees is reachable.

For extraction, follow reachable zero paths after setting the sign to zero. A pointer charges its row, a comparison charges its loser, and markers and choices charge their owners. Check that the charged rows meet each test activated by a missing edge. The saved run yields rows 0 and 2. Looking up their edges verifies just row 2 and recovers $(1,0)$. The negative controls change the accuracy, a repeated answer, the supplied solution, a coordinate, the entire returned tree or one reachable leaf. A separate empty-graph check rejects the original output.

This small learner handles a known family of 16 graphs. It uses a two-bucket example and simplified tests. The instance verifies the oracle, larger output, error counting and path decoder together. It gives no evidence that a learner can discover the graph in arbitrary instances. It does not instantiate the asymptotic parameter bounds.

## File format

The gzip file contains one JSON object. The fields `n`, `s` and `epsilon` give the input length, leaf promise and rational tolerance as a numerator-denominator pair. The integer `edges` is a bit mask and `clique` lists two column numbers. Each item in `queries` is an input integer and an answer bit. Bit 0 is the least significant bit and omitted high bits are zero. In both `promise` and `return` a leaf is 0 or 1 and a branch is `[coordinate, zero_child, one_child]`. All branches are written out before compression. There are no shared node references.

The uncompressed canonical JSON is 456,620 bytes. Its SHA-256 is `f36348e0cfda5c7746c6b73dffdbdb5abd7f8701e57c857f102146d8ad393a5e`.

## Other checks

| File | What it exercises |
| --- | --- |
| [markers.py](markers.py) | All 16 graphs, including the 15 with solutions. Tests 600,000 configurations in which the preliminary list may hide a second marked row. |
| [graph.py](graph.py) | A separate example with repeated tests and inconsistent paths. Also checks disjoint repairs and a parity example at nine probes on three rows. |
| [threshold.py](threshold.py) | Enumerates the functions possible at each adaptive depth on four edge bits. It checks recovery from graphs with at most that many missing edges and the failure at depth four. Also verifies disjoint repairs in five small fields. |
| [tensor.py](tensor.py) | Predicts entries from line lists, removes bad tables and rounds at an endpoint even when tentative tables fail global polynomial consistency. |
| [pools.py](pools.py) | Tests joint slot placements, partial masks and 256 comparisons sharing 128 bits. Counts triples to certify the design and exercises 3,776 pin sets. |
| [buckets.py](buckets.py) | Checks cyclic density, names and inspections. Replacing the inclusive rank comparison by a strict one gives 331,716 failures among 743,932 pairs of hypothetical high-start sets. At length eight only the all-ones signal is eligible. All 28 realizable pairs of eligible buckets fail with the strict rule. |
| [ordered.py](ordered.py) | Tests all 16,384 binary two-by-seven systems and all inputs. Reversing the pivot priority breaks the conclusion at input zero for 6,912 systems, and on at least one input for 12,195 systems. It also checks all 256 Boolean maps on three bits, including 240 nonlinear maps. |
| [deterministic.py](deterministic.py) | Checks 197,758 pairings with multiplicities, 8,672 nonconstant characters of small mixing graphs and an exact conditional-expectation construction of a six-word code. |
| [scales.py](scales.py) | Uses integer bounds for 36 randomized and 36 deterministic parameter choices. Checks the costs jointly. Very large field sizes are represented by their exponents. |

Each row is a separate finite calculation. In particular the scale tests do not generate the corresponding enormous tables or prove the universal estimates. See the [verification record](../verification.md) for the separate Lean results.
