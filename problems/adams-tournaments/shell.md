# Second neighborhoods and cycle-decreasing arc reversals in tournaments

[Paper](shell.pdf) · [LaTeX](shell.tex) · [Source bundle](shell-arxiv.tar.gz) · [Head table](shell-choices.txt) · [Status and references](reversal-status.md) · [Formal scope](lean/dense/README.md)

**20 December 2026.** See the [later local matching and triangle bounds](windows.md). This is a computer-assisted partial result. The full conjecture remains open. The count sums simple directed cycles of all lengths at least three, identifying cyclic rotations. Each comparison reverses a single arc. A tie does not qualify.

## The result

Let $x$ beat precisely four vertices $O$, each with outdegree at least four. Let $B$ consist of vertices at directed distance exactly two from $x$. If $|B|\le6$, some arc with both ends in $\{x\}\cup O$ strictly decreases the total on reversal. The choice works for every orientation inside $B$, every size and orientation of the rest of the tournament and every pattern of arcs between the rest and $B$. The rest must beat $x$ and $O$ by definition.

Together with the [outdegree-three argument](minimum-neighborhood.md), this means every vertex of outdegree four in a strong counterexample has **at least seven second out-neighbors**. Apply the same statement in the converse at indegree four. This improves the [small-shore bound](terminal-cuts.md) for this particular five-vertex set.

## Using the certificate

1. Write $K=\{x\}\cup O$. For each $u\to v$ in $K$, test for a two-step forward path and a two-step return. The middle vertex may belong to $B$. If the return exists and the forward path does not, choose this arc. The [injection](structure.md) proves strict descent. In particular this covers a source in $O$.
2. Otherwise label $O$ by one of the two possible types. For type 0 the outgoing masks on labels 0 through 3 are `2 4 9 3`. For type 1 they are `10 12 9 0`. Bit $j$ in row $i$ represents $i\to j$.
3. For each $b\in B$ form a mask whose bit $i$ records $i\to b$. Sort these masks, including repetitions. Look up the line beginning with $|B|$, the type and the sorted masks in [shell-choices.txt](shell-choices.txt). The last number is $2^y$. Choose $x\to y$ in the original labelling.

For example `6 0 1 1 1 7 11 14 2` selects head 1. The [worked example](shell-direct.txt) has 14 vertices, no nontrivial proper module, vertex connectivity four, and a shortcut on every arc. Every cut with at least three vertices on both sides has at least nine arcs in each direction. The chosen reversal takes the total from **2,406,282 to 2,278,846**. All 91 reversal totals are recorded. This graph is distinct from the [earlier order-fourteen example](fourteen-mark.txt).

## Why the exterior is covered

Each maximal exterior run on a simple path between core vertices attaches to the preceding vertex of $B$. It makes that vertex mandatory and changes its outgoing row to the row of the last exterior letter. Every assignment of disjoint runs contracts and expands uniquely. For each possible set of mandatory labels, give every ordered pair in $B$ its own Boolean variable. This relaxation includes every actual compressed graph. It can also allow both orientations or neither.

For a proposed head $y$, sum path monomials from $x$ to $y$ and subtract those from $y$ to $x$. Pay each positive unit by a distinct negative unit on a divisor, after combining equal terms. The resulting polynomial is nonpositive on every input. The same head works for every set of mandatory labels. The direct path occurs exactly once, with the empty assignment. Subtracting it yields the strict inequality for actual cycle counts.

| Second neighbors | Retained profiles | Profile and support pairs | Chosen heads maximizing outdegree among those with at least two wins in $O$ |
| ---: | ---: | ---: | ---: |
| 4 | 46 | 736 | 46 |
| 5 | 1,273 | 40,736 | 1,273 |
| 6 | 11,550 | 739,200 | 11,533 |
| **Total** | **12,869** | **780,672** | **12,852** |

There are no retained profiles below four. The 17 other choices are all head 1 in type 0. The table supplies witnesses. It makes no claim that alternative heads fail, or that the chosen heads are unique.

## Verification

The [generator](shell.cpp) checks 108,528 multisets with their types, of which 28,254 satisfy the degree constraints. It counts paths at both endpoints, attempts a greedy allocation, then uses exact integer flow when needed. The [generator report](shell.txt) and [head table](shell-choices.txt) are sufficient inputs to reproduce the selection.

The [independent verifier](shell-check.cpp) enumerates all 64 labelled four-vertex tournaments and generates columns by stars and bars. It removes $x$ before counting, includes the singleton $y$ and checks capacity by a separate matching procedure. Every supplied head must pass. Missing, repeated and extraneous profiles fail. See [its report](shell-check.txt). The arithmetic totals are diagnostics. They cannot stand in for the individual comparisons.

The [completion check](shell-controls.py) expands all 92 assignments of exterior paths for the order-fourteen graph and groups them into 76 records. It recovers the path counts for all four outgoing choices. The [direct check](shell-direct.cpp) rebuilds each reversed graph and counts cycles at their least label. The [independent audit](shell-audit.py) also counts cycles at every possible start and divides by the length. On the [prime basin examples](basin-cuts.md), it recounts cycles by assigning paths to gaps between visited members of the root triangle. The [results](shell-audit.txt) check 54 labelled reversals over both orientations, including the root triangle. Each root reversal increases the total by 5,213 at order 18 and 60,139,915 at order 27.

At order 18 each minimum tail has degree three and a source in its out-neighborhood. At order 27 the minimum tails have degree four but have 18 second neighbors, or 22 in the converse. The theorem does not apply there. All outgoing reversals at those tails nevertheless work. [Labelled tests](shell-controls.txt)

The negative control changes the first certificate head from 3 to 1. In the relaxation, activating the last three terminals and allowing all twelve ordered steps gives 828 forward and 810 return paths for the wrong head. The verifier rejects it at support 14. Direct evaluation of all 65,536 inputs for each head finds five violations for head 1 and none for head 3. These relaxed violations need not be realizable in tournaments.

### Reproduction

Use Python 3.10 or newer with assertions enabled and a C++17 compiler supporting the built-in bit operations and 128-bit integers for the basin programs. In this directory or the extracted `anc` directory run one command according to the desired scope.

~~~sh
sh shell-replay.sh controls
sh shell-replay.sh check
sh shell-replay.sh full
~~~

`controls` runs the examples, both basin tables and the altered-head test. `check` adds an independent check of every certificate row. `full` also regenerates the head table from scratch. The two full enumeration programs take substantially longer than the controls. Each run uses a fresh directory. To compile the article from this repository with Python 3.12 or newer and pdfLaTeX, run `python3 -B reversal-bundle.py shell`. The script compares every input with the extracted source archive before compiling three times.

[Shell.lean](lean/dense/Shell.lean) proves the Boolean divisor comparison, the finite transfer inequality and the implication to the original cycle counts from a displayed path decomposition and valid transfers. [PathBridge.lean](lean/dense/PathBridge.lean) proves the path identity. The compression bijection is a written proof. The enumeration and certificates are external computations. A clean Lean 4.33.1 rebuild of all 22 modules matched the [84-declaration axiom report](lean/dense/axioms.txt). There are no placeholders or unproved problem-specific axioms.

### Review and credit

Separate fresh-context Codex reviews checked the mathematical argument and the programs. They reproduced the profile inventory and the order-fourteen totals. The article review checked all supports on the six-terminal example. The certificate review also checked the displayed basin flips and the incorrect head independently. Review led to explicit treatment of the early shortcut case for modules, precise quantifiers on the earlier results, a distinction between existence and uniqueness, and explicit certificate lookup. The final negative control reaches the matching test before the score preference test. These are internal checks. The preprint has no external peer review or arXiv submission.

Nazeeh Abdul-Hadi selected the question, prioritized prime tournaments, specified the exact cycle convention and directed the obstruction checks, verification and release. OpenAI Codex developed the arguments and code, ran the checks and prepared the manuscript. The [source record](reversal-status.md) credits prior mathematical work and the [Lean attribution](lean/dense/README.md#attribution) identifies the upstream definitions and path proof.

## What remains open

A smallest counterexample would be strong, have [at least 14 vertices](thirteen.md) and have minimum indegree and outdegree at least four. At degree four the new argument stops when there are at least seven second neighbors and the two-step test fails. Larger minimum degrees remain possible. The [small-cut](terminal-cuts.md), [module](module-bound.md) and [local score-order](sparse.md) results also restrict this class. The [stable-vertex examples](extreme.md) and [paired score examples](gap-pair.md) exclude general selection rules. None of them is a counterexample to existence.
