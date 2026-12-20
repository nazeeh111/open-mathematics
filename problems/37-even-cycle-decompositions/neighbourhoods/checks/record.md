# Verification and credit

Theorem 1.1 is a partial result on [Markström’s question](https://doi.org/10.1016/j.disc.2011.12.007), [Diko and Mazák, Question 4](https://arxiv.org/html/2611.41240v1#S7). The remaining cases include graphs with many disjoint small cuts. The paper supplies a sufficient condition, with no claim that 16 is the optimal girth threshold.

[Paper](../paper.pdf) · [Source archive](../arxiv.tar.gz) · [Reproduction](README.md) · [Formal coverage](../lean/README.md)

## Proof and independent checks

The proof adapts the cycle selection in [Small separators](../../distant/) and the signed reduction in [Cyclic edge cuts](../../boundary/). For the signed lemma, edge connectivity excludes a repeated visit at the exceptional component. In the new transfer proof the five fixed zero bits force every other edge of a positive boundary to be paired with one of them. A short cycle then rules this out. The new depth condition distinguishes vertices with one and two neighbours outside the region. Its second application inside a smaller set retains all eligible vertices.

Four separate internal proof reviews covered the transfer, the choice of a cycle and dense sets, the remaining small sets, and the positive example with both readers. The small-set review led to making two quantifier scopes explicit. The seven-contact upper bound uses the ten-edge hypothesis, and its last equality argument retains the assumption of distinct contact vertices.

* [estimates.py](estimates.py) passed 1,813 exact rational and integer comparisons. These include the breakpoints for the [irregular Moore bound](https://doi.org/10.1007/s003730200002) and the [entropy walk count](https://arxiv.org/abs/1011.1058). An independent calculation used integer pairs for the successive small-set bounds and checked the transitions of the depth function.
* [local.py](local.py) tested 5,465 local boundary profiles. All 12 with positive gain had five fixed zeros and the required pairing. The signed test with a two-vertex separator checked all 65,534 nonempty proper shores and found maximum signed packing four.
* [words.py](words.py) checked the matrices of Proposition 5.1, all 4,373 reduced words of lengths zero through seven, all 12 endpoint distances against the 485 words through length five, and a surviving 16-cycle. It rejected three damaged inputs. A third calculation using ordered images of three projective points verified the word calculations.
* [edges.py](edges.py) traversed all 148,824 elements in the starting graph in quaternion coordinates, found girth 16 and diameter 15, and rebuilt the 297,651-vertex graph. The replay consumed all 595,302 edges exactly once. It found two 16-cycles, 11,022 cycles of length 54, and one 82-cycle. Connectivity and the cut classification are proved in the text. This example is a positive certificate.

The [five Lean modules](../lean/) compiled with warnings as errors under Lean 4.36.0. Lean’s `leanchecker` replayed every module. The independent Nanoda kernel checked exports of all 55 named theorems with dependencies. Only the standard principles `propext`, `Classical.choice` and `Quot.sound` were permitted. Eleven numerical theorems have no axiom dependencies. The formal files contain no admissions or new axioms. The structural arguments, real-variable estimates, cited theorems and graph example are outside this coverage.

The source archive contains 23 members, including a SHA-256 manifest for the other 22. The source files and ancillary inputs were verified against the working copies. The article was compiled from the extracted sources in three passes without warnings. All 15 rendered pages were visually checked. The word reader was tested also in the extracted layout. Identical verification inputs were compared by content to reuse completed checks.

| File | SHA-256 |
|---|---|
| `paper.pdf` | `db97ab5cb65af454414144bede761dab6206a36861b0e5f83ada6a0e519408e5` |
| `arxiv.tar.gz` | `fa5e380451799d6dd70115ec24d8bfc963b9c2b42a37ff34e42479fabb768538` |

## Contributions

Nazeeh Abdul-Hadi chose the problem and directed the investigation. OpenAI Codex developed the proof, example, computations, formal files and manuscript. Separate Codex reviewers independently reconstructed the arguments and supplied additional numerical and graph checks, including the test of the two-vertex separator. The example uses the quaternion construction described by [Davidoff, Sarnak and Valette](https://doi.org/10.1017/CBO9780511615825). These reviews were internal. There has been no external peer review or arXiv submission.
