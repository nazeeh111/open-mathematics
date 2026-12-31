# What has been verified

The [paper](comparison.pdf) compares the infima at $T$ and $T+1$.
A distribution and an optimal rule are chosen separately at each
horizon. The denominator is the expectation of the sum of the
largest $k$ actual offers. An independent private seed is allowed.
Write $M=T+1-k$ for the pass budget and $D=\sqrt{kM/(T+1)}$.

The three questions have different proof obligations.

| Question | What suffices in the deletion argument |
| --- | --- |
| Weak monotonicity | The expected cost $Z$ is at most the loss $C=k(1-v_{k,T+1})$. |
| Strict monotonicity | $Z<C$. The difference is uniform over the shorter laws. |
| The quantitative bound | $C-Z>D/400$. Dividing by $MT$ gives the claimed gap. |

For $M=1$ the paper also gives a direct proof. No optimizer among
ordinary laws is assumed. The lower comparison is a statement
about ratios of expectations. A fixed-law reversal is compatible
with all three conclusions.

## Computer-assisted argument

The paper is an unrefereed author claim. Its formal input is
[the direct application](../uniform-lower-bound/anc/Check.lean)
of [ReachComplete](../monotonicity/lean/Prophet58/ReachComplete.lean).
It establishes the $1/400$ bound if $k\le4$, $M\le12$,
$k\ge44M$ or $D\ge73$. The source archive includes the 451 project
modules in that dependency tree and the application. The law-level
transfer and lower estimate on $C$ are also formalized.

The external proof obligations are Propositions 5.4 and 6.2.
The first checks 21,118 plans, covering 198,080,628 required pairs.
The second checks 39 ranges of capacities and 19 regions of the
scaled parameters, including unbounded pass budgets. They cover
more than is needed for the separate Lean reduction below.

The local recursions and enclosures were recomputed from their
inputs. The first implementation reproduced the published rectangle
and continuous outputs byte for byte. Independent internal inspection
found an error in the old second rectangle implementation. See
[the exact witness, repair and full accounting](correction.md).
All 21,118 second outputs were recomputed from the repaired source.
The second continuous results were recomputed with the unchanged
source. No stored margin is an input to the local tests.

| Calculation | Least lower bound on $(C-Z)/D$ for rectangles | Least lower bound for continuous regions |
| --- | --- | --- |
| First | 0.002500096 on row 4444 | 0.002534441 on row 28 |
| Second, corrected | 0.002500272 on row 4444 | 0.002526289 on row 18 |

The displayed lower bounds are rounded down to billionths.
The two programs share the rectangle plans and the continuous
proposal routine. They check their own enclosures. Their agreement
is a check on the proof and does not give formal verification of
the external programs.

### Reproduce the article

Extract [arxiv.tar.gz](arxiv.tar.gz) in an empty directory and run

```sh
for pass in 1 2 3; do
  pdflatex -halt-on-error -no-shell-escape comparison.tex || exit 1
done
python3 -I -B anc/affine.py
python3 -I -B anc/derivative.py
python3 -I -B anc/alternate/edge.py
sh anc/replay.sh
sh anc/verify.sh
```

Use Python 3.10 or later, a C++17 compiler with 128-bit integers
and the indicated sanitizers, a standard LaTeX installation with
AMS classes, and Lean 4.19.0 with the supplied Lake manifest.
The integer calculations can take considerable time. The two
Python checks before the edge test use different enclosures of
the stopped-loss inequality. The last two commands recompute
the cost comparisons and build the formal input, respectively.

To reconstruct the archive from this directory run
`python3 -I -B audit/package.py /path/to/new.tar.gz`.
The article was rebuilt in an empty extraction. All 28 pages were
inspected and the result matched the repository PDF byte for byte
using the same TeX installation with `SOURCE_DATE_EPOCH=1798675200`
and `FORCE_SOURCE_DATE=1`. The article has not been submitted to arXiv.

## Formal reduction for the two monotonicity questions

[Row18](anc/Row18.lean) proves strict decrease for every $k\ge5$
at $M=18$. The smaller capacities were already covered. The
[quadratic estimate](anc/Comparison/Ratio.lean) proves strict
decrease when $M\ge18$ and $k\ge8M+108$. The [count](anc/Region.lean)
uses an injective map of the rectangle $19\le M\le56$,
$108\le k-8M\le639$ and a disjoint row. It subtracts previously
covered pairs before computing the difference.

| Step | Removed | Remaining |
| --- | ---: | ---: |
| [Earlier reduction](../adaptive-mesh/anc/Lag/Count.lean) | | 11,321,285 |
| [First two intervals](anc/Window.lean) | 17 | 11,321,268 |
| [Five selections from 2,000 passes](anc/Narrow.lean) | 3,900 | 11,317,368 |
| [Rest of the row and the strip](anc/Region.lean) | 20,978 | 11,296,390 |

Both equivalences are written out in [Row18](anc/Row18.lean).
The strict comparison outside this set holds with arbitrary, possibly
different independent seed laws at the two horizons. No part of this
count assumes the quantitative bound in the remaining set.

[The lookup program](audit/cases.py) independently reads the threshold
tree from Lean. It checks both scalar tests against the first and
corrected results and assigns each outstanding pair exactly once.

| Part of the external proof | Assigned pairs | Contributing rows |
| --- | ---: | ---: |
| Rectangles | 3,331,585 | 17,779 |
| Fixed capacity ranges | 7,916,298 | 28 |
| Region 41 | 48,507 | 1 |

These counts concern the selected reduction. A pair inside it may
have another proof. The original external programs cover the full
family of inequalities in the paper. A coverage check alone cannot
establish either of the two cost estimates inside Lean.

### Reproduce the formal work in the checkout

The new comparison modules are separate from the formal subtheorem
included in the article archive. Install the pinned dependencies in
[the project](../monotonicity/lean) and use a fresh output directory
for each command. Run from this directory.

```sh
(cd ../monotonicity/lean && lake exe cache get)
python3 -I -B kernel/build.py Comparison.EncounterMin /path/to/paths-build
python3 -I -B kernel/build.py First /path/to/single-build
python3 -I -B kernel/build.py Check /path/to/paper-build
python3 -I -B kernel/build.py VerifiedScope /path/to/reduction-build
python3 -I -B audit/cases.py
python3 -I -B audit/changes.py
```

The driver checks dependency revisions, excludes project objects
from its external import path, compiles the transitive project
sources, and records the source and object digests. It rechecks
the digests around a [kernel replay](kernel/Replay.lean).
The replay imports Mathlib as a dependency and reads the project
objects as data. It checks declaration types and duplicate proofs.
It excludes unsafe and partial implementation entries and rejects
logical dependencies on them or on axioms outside `propext`,
`Classical.choice` and `Quot.sound`. This is a project replay
relative to the pinned Lean and Mathlib environment.

The independent replays completed so far include the 195-module
`First` comparison at $k=5,T=22$ and the 74-module
`Comparison.EncounterMin` conditional comparison. In the latter run
the kernel checked 1,551 distinct declarations and two additional
proofs. The audit skipped 216 unsafe or partial implementation entries,
including seven generated unsafe axioms. It checked that no logical
declaration depended on these. The complete reported logical axiom
set was `propext`, `Quot.sound` and `Classical.choice`.

The paper's 452 project sources compiled from an empty project build.
The comparison with the extracted archive included every source and
all 452 objects were bound to their sources. Separately, the expanded
834-module reduction compiled with installed project dependencies.
Its import inventory and all 40 named conclusions were checked in
the resulting objects. These checks establish less than a clean
kernel replay of those larger builds. Neither smaller replay proves
the universal statement. The article and the extra formal results
have different dependency trees.

### What the new local argument proves

[Four corner tests](rectangles.md) give a sufficient local inequality
on a whole rectangle of budgets. The same argument extends a finite
test to an unbounded interval of pass budgets using a supporting
line. These implications and the application to the two infima are
checked in [Lean](anc/Comparison/Timeline.lean). They require functions
satisfying the local tests and a bound on the total charge. Neither
the four-corner lemma nor its application supplies such functions for
the full family. The counts above do not subtract a conditional result.

## Review and credit

The [ORdős entry](https://github.com/ordos-problems/ordos-problems.github.io/blob/main/api/problems/kunit-prophet-iid-monotonicity-in-T.json)
listed the problem as open when checked on 31 December 2026.
The public review of the two-choice result has narrower scope.
Separate Codex readers examined the model, the deletion, the
enclosures and the new signed comparison. These were internal checks.
They led to the correction above, two missing standalone imports
and clarifications about interior visits and the initial forward mass.

Nazeeh Abdul-Hadi selected the problem and model, directed the
investigation and required the uniform comparison, independent
checks, formalization and reproducible release. OpenAI Codex
developed the arguments and code, wrote the text and performed
the computations and internal reviews.
