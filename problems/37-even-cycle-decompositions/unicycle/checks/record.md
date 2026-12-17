# Verification record

The [article](../paper.pdf) proves a sufficient condition for decomposability with no finite census assumption. The [supplementary tests](README.md) exercise the transitions, the linear forms and six graphs. The original existence question is open.

## Checks on the extracted files

The two graphs of Section 6 passed separate checks of simplicity, degree four, absence of triangles, connectivity after every deletion of at most two vertices, the vertex partition and the stated obstruction to the earlier test. The reader checked that every edge is assigned exactly once and that each layer is bipartite and even at every vertex. Flipping the first layer bit caused rejection in both graphs. Regeneration reproduced [the layer words](examples.json) byte for byte.

| Vertices | Cycle positions with attached paths | Edge counts in the two layers |
| ---: | ---: | ---: |
| 51 | 4 | 50 and 52 |
| 60 | 5 | 62 and 58 |

The additional tests use a separate implementation of the equations. All 64 ordered branch triples and 16 ordered pairs at a cycle position were tested. Closure of the four-state relations gave 6,415 states in the ordinary calculation and 528 states with prescribed switches. The two-form lemma was checked on every labelled simple 2-connected graph of orders three through six, including equal forms.

The paired-tree test compared the predicted formula to direct layer assignments on the generated orders four and six. The numbers of rooted shape and pairing cases were 7 and 515. The 2,111,232 assignments include 254,608 nonadjustable cases, of which 25,792 had equal inputs. Four other graphs of orders 19, 23, 24 and 36 have triangles. The two layer sizes obtained on these were respectively 20 and 18, 22 and 24, 26 and 22, 36 and 36. The last uses two switches at equal positions with different flags.

The [Lean check](../lean/README.md) compiled all six modules including the two shared ones with warnings treated as errors. Lean 4.36.0 and `leanchecker` accepted the modules. The 15 named claims in [UCheck](../lean/UCheck.lean) and their dependencies were exported from Travel. Nanoda checked 1,576 declarations with no errors. The dependencies use only the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`, with no admissions or added axioms. These claims verify the branch and closing arguments for arbitrary trees and lists satisfying their hypotheses. The graph reduction, the choice of a bond, suppression and final extension are mathematical arguments in the paper.

The [bundle](../arxiv.tar.gz) has 21 members, including a manifest covering the 20 other files. The three-pass pdfLaTeX build had no warnings, missing characters or box diagnostics. All eight rendered pages were visually checked. The SHA-256 hashes are

```text
8f567c7f838949642c04693f721879831106e61ac85757f33b4aad92feb9b963  paper.pdf
e983af10858e504136206068ddf754d994a7fd34a442fb25f6c66d8301d2de9a  arxiv.tar.gz
```

## Credit

[Markström](https://doi.org/10.1016/j.disc.2011.12.007) posed the question. [Diko and Mazák](https://arxiv.org/abs/2611.41240v1) list it as Question 4. This article develops [Section 24 of the separating-triples paper](https://github.com/nazeeh111/open-mathematics/tree/4d0fd7ac368a05bdb1de25c71ebb4278bce44e94/problems/37-even-cycle-decompositions/separators).

Nazeeh Abdul-Hadi selected the problem and directed the investigation. OpenAI Codex developed the proof, manuscript, examples and formal work. A separate Codex review in a fresh context checked the mathematical proof and provided the core of `audit.py`, `paired.py` and `lift.py`. This review was confined to the stated theorem. There has been no external peer review.
