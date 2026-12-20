# Checking a covering tree

A point in the ordered chart has twenty signed minors `p`, with `p[0] = 1`. Each node describes a candidate outside all 28 terminal regions. The target is a contradiction at every leaf. The [Lean checker](../lean/GTZ/Checker.lean) proves that closing the initial node implies `GTZ.BoxCover`.

## Reproduce the root certificate

The [compressed tree](cover.txt.gz) is the input to the independent audit. Its [Lean translation](../lean/GTZ/Generated/Root.lean) is checked in so a clean Lake build needs no external search or Python step. From the problem directory, run

```sh
python3 certificate/test.py
python3 certificate/audit.py
python3 certificate/emit.py --check
```

The commands test malformed data and export scaling, check every integer coefficient from the prescribed initial state, then regenerate and compare all 104 Lean files in memory. The root imports a tree of 103 verification modules. Run the [Lean checks](../lean/) separately or use [the complete verifier](../verify.sh).

The tree has 117 score branches, 892 signed interval splits and 1,010 contradiction leaves. The greatest branch depth is 123, excluding bound updates. The 17,373 new endpoint bounds and the leaves together use 18,383 exact combinations with 1,286,119 terms. Search counters include discarded branches. The saved tree determines the proof counts.

## Arithmetic

The variables in a linear form are the constant 1, squares 1 through 19 and signed coordinates 1 through 19. Bounds refer to the real quantity $2^{20}p_i$. Only their endpoints are integers. The square secants and product planes in [Envelopes](../lean/GTZ/Envelopes.lean) use scale $2^{40}$. At an active support the [separation lemma](../lean/GTZ/Away.lean) proves $160000\sum_{j\notin F}q_j\ge 1$ outside the corresponding region.

Each row denotes a nonnegative linear form. A combination is a sequence of decimal triples giving a row tag, argument and nonnegative integer multiplier. The [search](search.cpp) uses floating-point linear programming to choose the multipliers and integer residuals to cancel the variables. The checker never relies on the accuracy of a pivot, an optimality claim or an infeasibility verdict.

| Tags | Rows |
| --- | --- |
| 0–3 | $q_i$, $1-q_i$, $1+p_i$, $1-p_i$ |
| 4–6 | $q_1-q_i$, $p_1-p_i$, $p_1+p_i$ for entry indices |
| 7–8 | Square and signed order for $(1,2),(2,3),(2,4),(4,7)$ |
| 9 | $25a_i-125q_i+q_{i^c}$, valid under either alternative |
| 10–12 | $-D_i$, $a_i-10q_i$, $b_i-25q_i$ under the corresponding alternative |
| 13 | Separation for an active support, indexed by A, the nine row and nine column choices for B, then the nine choices for C |
| 14 | $D_i$, available on the second branch |
| 1000, 1100, 1200 | Square secant, signed lower bound, signed upper bound |
| 1300 + i | Square tangent with the argument as contact numerator |
| 2000 | Cofactor plane. The argument encodes the cofactor and three binary choices |
| 3000 | Determinant plane. The argument encodes the expansion row and four binary choices |

## Grammar and trust boundary

The root has no inputs from the search. It uses the box and the two score inequalities proved in [Facets](../lean/GTZ/Facets.lean). The file contains one tree in preorder.

* `A i` has two children. The first assumes $D_i\le 0$. The second assumes both remaining inequalities and $D_i\ge0$. Indeed, if the first branch fails then $D_i>0$. Keeping equality in both branches is safe.
* `S i m` has two children. One assumes $2^{20}p_i\le m$ and the other assumes $2^{20}p_i\ge m$.
* One or more `B i side m triples...` lines followed by `E` have one child. Each combination equals $2^{64}$ times the proposed bound. Side zero means $2^{20}p_i-m\ge 0$ and side one means the reverse. Every calculation in a batch uses the same parent box.
* `L triples...` has no children. The combination equals the constant $-1$.

[The integer audit](audit.py) reconstructs the neighborhood of a triple by set intersection and checks all 39 coefficients separately. [The exporter](emit.py) splits the tree into Lean modules. [ReadRows](../lean/GTZ/ReadRows.lean) elaborates the triples as ordinary lists. [Link](../lean/GTZ/Link.lean) requires all endpoints and both sets of branch flags to agree across module boundaries. [Pack](../lean/GTZ/Pack.lean) proves that signed integer evaluation at radix $2^{112}$ is conclusive under the checked coefficient bound. A missing branch, failed cancellation or excessive mass cannot prove the root.

The compiler and the Python scripts need no mathematical trust. In particular, editing the tree or changing the numerical search cannot change the target of [the checker](../lean/GTZ/Checker.lean). See the [regression cases](../lean/CertificateControls.lean) for a separating combination that fails on the entire domain and for checks of incomplete trees and radix overflow.

## Search and checkpoint recovery

From the problem directory, a C++17 compiler supporting POSIX threads and signed 128-bit integers can build the search tool. The numeric search uses up to six workers. The optional directory argument enables atomic checkpoint files. A fresh search can follow a different tree depending on floating-point behavior.

```sh
mkdir -p .build
c++ -std=c++17 -O3 -pthread -Wall -Wextra certificate/search.cpp -o .build/search
.build/search .build/parts > .build/candidate.txt
python3 certificate/audit.py .build/candidate.txt
```

Run the same command again to reuse completed subtrees. Use one search per checkpoint directory. Each checkpoint records the full starting bounds and alternatives, the required endpoint mask, and a complete subtree. Reuse requires matching the state itself, including every endpoint. The filename is a lookup hint. Use a new directory if the search rules change. Passing a single file ending in `.proof` to the audit checks only its subtree, taking its starting state as given. The root audit always starts at the prescribed domain. An interrupted process, a zero exit status, a progress message or a collection of checked subtrees is insufficient evidence of coverage.

The Lean export accepts a plain tree or a gzip-compressed one. It writes a set of modules under `lean/GTZ/Generated/`. Check the last theorem against the required type `GTZ.Cert.Closed GTZ.Cert.initial`, then apply `GTZ.Cert.cover` to obtain the real covering statement. Use a separate destination when testing an experimental tree, for example `python3 certificate/emit.py .build/candidate.txt .build/preview`. The [reader](../lean/GTZ/ReadRows.lean) and [domain comparison](../lean/GTZ/Link.lean) are used only by this route.

## Tests

Run `python3 certificate/test.py` for malformed input, a boundary calculation and a balanced 65,536-leaf stress test of the exporter. The stress test checks module size and composition only. It does not purport to prove anything about the initial box.

Products in a cofactor use cyclic row order in the search. In the second row, the Lean identity lists the other factor first in both products. Swapping factors interchanges the two upper planes and leaves each lower plane invariant. The reader translates these two corner bits before constructing a term. The checked real inequalities are unchanged.
