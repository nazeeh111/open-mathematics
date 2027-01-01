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
transfer and lower estimate on $C$ are also formalized. In the archive,
[MomentLoss](../monotonicity/lean/Prophet58/MomentLoss.lean) gives
`Moment.original_loss` and [MomentData](../monotonicity/lean/Prophet58/MomentData.lean)
supplies its grid proof `Moment.Jet.checked`. The polynomial
[Moment.target](../monotonicity/lean/Prophet58/MomentFormula.lean) is
exactly (4.2), evaluated at $D/M,D/k$. The separate reduction also
contains the application [MomentComplete](../monotonicity/lean/Prophet58/MomentComplete.lean).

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

A fresh internal reader recomputed the tightest plan, row 4444, using
exact powers for the two jump bounds, unrounded interpolation weights
and a finer grid of heights. The upper bound rounded up in units of
$2^{-46}$ was 69,841,052,866,482. Both recorded ceilings are larger.
For row 3078 the reader recomputed the truncated beta moment directly.
The floor in the same units was 512,540,071,770, below both reported
ceilings. The reader also checked all the final scalar comparisons
and coverage, and sampled 3,234 rational cases of the triangular
integral. These are separate tests of steps in the two calculations.

### A restriction that changes the sign

[Theorem 8.1](comparison.pdf#page=18) concerns a smaller class of laws.
The [program](anc/spacing.py) computes the 23-draw Bellman optimum by
fractions. For 24 draws it multiplies polynomials with integer
coefficients. The signs apply to whole intervals, including the
endpoints. No estimate from the unrestricted proof is needed.

An independent internal check took the policies directly from Table 1,
propagated the visits forward, and recovered the polynomials by finite
differences. All 2,920 coefficients in the four individual comparisons
were positive. The seven rows with distinct rules had 1,015 positive
determinant coefficients. The other three determinants were identically
zero. Direct multinomial counts also reproduced the shorter fraction.
The proof of closure concerns **nondecreasing** changes of rewards.
The example on page 20 shows why their order matters. This separate
result uses exact arithmetic outside Lean.

### Rational bounds for every horizon

[Theorem 9.1](comparison.pdf#page=21) bounds the relative error from
joining the prophet's expected counts at a grid of tail probabilities.
The upper and lower estimates have the same dependence on the number
of grid cells and on both budgets. The lower estimate concerns the
interpolation. It does not give a lower bound for the number of values
in every bad law. [Corollary 9.2](comparison.pdf#page=23) combines
the upper estimate with the computer-assisted adjacent inequality
to produce a rational witness.

The [block argument](comparison.pdf#page=23) goes in the other
direction. It bounds how much the ratio can fall across **any**
number of extra draws. Its optimality statement fixes one cutoff
per label, independent of the realized length of the block. It
does not optimize over all ways to play within a block. Two internal
reviewers checked the mathematical arguments for the grid and the
blocks separately. They are outside the Lean proof.

In [the rational solver](anc/layers.py), let $n>k$ be the last
horizon and let $\epsilon$ be the grid tolerance. The solver uses a
separate adaptive grid. On each interval it checks the chord against
the lesser of the two endpoint tangents at their intersection.
The grid game has finitely many deterministic policies. The solver
adds policies found by Bellman's recursion and uses lexicographic
pivoting with fractions. The final checks compare the value of an
ordinary law with the coverage of a mixture of policies. They suffice
regardless of how the two witnesses were found.

For a requested interval width $0<\eta<1$, take
$n=k+\lceil k/\eta\rceil$ and $\epsilon=\eta/2$. Before rounding
for display, the width is at most
$\epsilon+k/[2(n-k)+1]<\eta$. The proof in
[Section 9.2](comparison.pdf#page=24) gives two ways to use this
calculation. Solving only at $n$ uses monotonicity. With `--prefix`
the solver also checks the earlier horizons and takes the minimum
of the lower bounds and the minimum of the upper bounds. The block
comparison controls every later horizon. This second method for
the all-horizon infimum uses no external cost calculation.
The program prints endpoints rounded out to ten decimal places.
It returns exact fractions from `bounds` and can print the law and
policies with `--witness`. A fine tolerance can require very large
rational programs.

For example, three choices through 16 draws at tolerance $1/50$
give the interval $[0.7934136781,0.8977387544]$ by either method.
This is a small reproducibility example. Tests compared the binomial
formula with a direct sum, checked the policy on intervening layers,
and enumerated outcomes in small games covering one choice and one
pass. These finite tests supplement the proofs.

### Reproduce the article

Extract [arxiv.tar.gz](arxiv.tar.gz) in an empty directory and run

```sh
for pass in 1 2 3; do
  pdflatex -halt-on-error -no-shell-escape comparison.tex || exit 1
done
python3 -I -B anc/affine.py
python3 -I -B anc/derivative.py
python3 -I -B anc/spacing.py
python3 -I -B anc/layers.py 3 16 1/50 --prefix
python3 -I -B anc/alternate/edge.py
sh anc/replay.sh
sh anc/verify.sh
```

Use Python 3.10 or later, a C++17 compiler with 128-bit integers
and the indicated sanitizers, a standard LaTeX installation with
AMS classes, and Lean 4.19.0 with the supplied Lake manifest.
The first two Python checks use different enclosures of the
stopped-loss inequality. The third checks the restricted class.
The fourth solves the three-choice example.
The last two commands recompute the cost comparisons and build the
formal input, respectively. They can take considerable time.

To reconstruct the archive from this directory run
`python3 -I -B audit/package.py /path/to/new.tar.gz`.
The article was rebuilt in an empty extraction. All 37 pages were
inspected and the result matched the repository PDF byte for byte
using the same TeX installation with `SOURCE_DATE_EPOCH=1798761600`
and `FORCE_SOURCE_DATE=1`. This revision adds `anc/layers.py`. All 484 other
ancillary files match the [preceding archive](https://github.com/nazeeh111/open-mathematics/blob/af2c95546fef714051601cb5afc1bf58f246d92b/problems/22-multi-unit-prophet-inequality/horizon-comparison/arxiv.tar.gz)
byte for byte, including the inputs, the two cost implementations and
the Lean sources. The revision reuses the full cost runs on those
inputs. The article has not been submitted to arXiv.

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
| [One table for many pass budgets](anc/ClockSixtyFiveScope.lean) | 1,300 | 11,295,090 |

The [last step](anc/ClockSixtyFiveScope.lean) proves that two disjoint
rectangles lie inside the preceding set. For $k=64,65,66$ they
contribute 300 pass budgets each, from 6,100 through 6,399. For
$k=67,68$ there are 200 each, from 6,200 through 6,399.
`ClockScope.weak_problem` and `ClockScope.strict_problem` prove
the two equivalences separately. Outside the set,
`ClockScope.outside_seeds` allows different private seed laws at
the two horizons. The count assumes no numerical margin on the
remaining set.

[The lookup program](audit/cases.py) independently reads the threshold
tree from Lean. It checks both scalar tests against the first and
corrected results and assigns each outstanding pair exactly once.

| Part of the external proof | Assigned pairs | Contributing rows |
| --- | ---: | ---: |
| Rectangles | 3,331,585 | 17,779 |
| Fixed capacity ranges | 7,914,998 | 28 |
| Region 41 | 48,507 | 1 |

These counts concern the selected reduction. A pair inside it may
have another proof. The original external programs cover the full
family of inequalities in the paper. A coverage check alone cannot
establish either of the two cost estimates inside Lean.

### The quantitative bound

The 11,295,090 count applies only to weak and strict decrease. For
the coefficient $1/400$, distinguish the article's boundary theorem
from additional results in the checkout. The latter include
[$M\le17$](../monotonicity/lean/Prophet58/BoundaryComplete.lean),
[$D\ge43$](../monotonicity/lean/Prophet58/SkewApply.lean),
[$5\le k\le9$ at $M=18$](anc/Pass18From5.lean),
[$k=5$ with $4911\le M\le5000$](anc/ChannelFive.lean)
and [$63\le k\le66$ with $M\ge6200$](anc/ClockSixtyFiveComparison.lean).
This list gives sufficient ranges. It does not give a finite reduction
for the coefficient. For example, when $k$ is fixed, $D$ approaches
$\sqrt{k}$ as the horizon grows. Thus a test requiring $D\ge43$
can never cover a fixed $k\le1849$, however long the horizon.

### Reproduce the formal work in the checkout

The new comparison modules are separate from the formal subtheorem
included in the article archive. Install the pinned dependencies in
[the project](../monotonicity/lean) and use a fresh output directory
for each build. To reproduce the current reduction, build
`ClockSixtyFiveScope`. It includes both `Row18` and the complete
clock table. The smaller targets below allow separate checks of
their inputs. Run from this directory.

```sh
(cd ../monotonicity/lean && lake exe cache get)
python3 -I -B kernel/build.py ClockSixtyFiveScope /path/to/combined-build
python3 -I -B kernel/build.py ClockSixtyFiveComparison /path/to/table-build
python3 -I -B kernel/build.py Comparison.Settlement /path/to/integer-build
python3 -I -B kernel/build.py Comparison.RaceSupport /path/to/order-build
python3 -I -B audit/squares.py
python3 -I -B audit/credit.py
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
declaration depended on these. The same three logical axioms sufficed.

### Project kernel replays

The article uses the application named `Check` from the uniform
lower bound. The earlier reduction uses `VerifiedScope`.
The last row covers the general clock test. The full table is
discussed separately below.

| Target | Project modules | Distinct declarations | Additional proofs | Named conclusions |
| --- | ---: | ---: | ---: | ---: |
| [Article input](verified/article-replay.txt) | [452](verified/article-sources.txt) | 8,442 | 25 | 7 |
| [Reduction through Row18](verified/reduction-replay.txt) | [834](verified/reduction-sources.txt) | 32,268 | 51 | 40 |
| [Ordered comparison](verified/race-replay.txt) | [113](verified/race-sources.txt) | 2,244 | 2 | 37 |
| [Clock test](verified/settlement-replay.txt) | [237](verified/settlement-sources.txt) | 4,784 | 6 | 48 |

The article and reduction builds started with empty project output
and only the pinned external imports. Where the builds overlap, a later build can reuse
the same freshly compiled object after checking its source and
dependencies. The commands above build each target independently.
For the article we checked every source against an extraction of
the archive. For the article, replay began while the last sources were still
compiling. The replay loop waited for the next complete object to
appear. It performed the same declaration checks. The repository
driver waits for compilation to finish before replay. The text
records omit the intermediate timestamps and build progress.

The kernel accepted `direct_outer`, `direct_outer_private` and the
two separate equivalences `Region.weak_problem` and
`Region.strict_problem` in their respective builds. In each replay
the complete logical axiom set was `propext`, `Quot.sound` and
`Classical.choice`. The article run excluded 567,405 implementation
entries, including 25 unsafe axioms. The reduction run excluded
607,106, including 69 unsafe axioms. The dependency checks exclude
any use of these entries in the logical results. The source and
object bindings were checked again after replay.

The ordered comparison reused 102 source-bound objects from the
isolated builds. Eleven additional modules were compiled in isolation.
The kernel replay began again from the external imports. It excluded
951 implementation entries, eight marked as unsafe axioms. The
dependency check returned the same three logical axioms. An initial
progress message printed the previous target name by mistake. It
was omitted from the excerpt. The manifest, the kernel input and all
37 accepted theorem names identify `Comparison.RaceSupport` as the
target. A separate internal audit matched the 113 sources and 159
project import edges. The reviewers inspected the model and receipts
without conducting a second complete build.

The 237-module replay excluded 1,629 implementation entries,
including 16 unsafe axioms. It verified the soundness of the test
through the original model.

### The worked table

Lean compiled [the full table](verified/table-compile.txt) and its
[319 source modules](verified/table-sources.txt) in the isolated
build. All 78 local claims use `decide +kernel`, directly or after
a proved equivalence. The three numerical statements require no
table hypothesis and printed only the three logical axioms above.
This record distinguishes kernel checking during compilation from
a separate replay of the full project dependency tree.

The [combined reduction](verified/combined.txt) uses 829 modules
from the earlier reduction and all 319 from the table. The 236
shared modules had identical sources, compiled files and direct
project dependencies. We checked the imports and owners of 124 named
theorems on the resulting 913-module graph. The last module was
compiled and separately replayed over those 912 compiled inputs.
It gave 37 logical declarations and the same three axioms.
We do not report either the 319-module or the 913-module tree
as independently replayed in full here. The command for
`ClockSixtyFiveScope` above requests one replay of the entire
combined graph.

**The two general cost estimates in the paper remain outside Lean.**
The new table proves a narrower comparison by a different argument.

### What would close the formal gap

The missing work in Propositions 5.4 and 6.2 is to derive the cost
at the root from each local inequality, including both boundary
extensions, rounding in the safe direction and interpolation over
the whole domain. A list of positive final margins cannot do this.
The final implication must use the appropriate coverage statement for
each of the three questions above.

The [ordered comparison](order.md) gives another route. Find functions
meeting the two branch inequalities with the same split and a bound
on the total charge that fits below $k(1-v_{k,T+1})$. The functions
can be interpolated between knots without paying an error in time.
The open step is to exhibit a family of these functions with a
uniform bound on their cost as both budgets vary.

The worked clock table required 78 local proofs. It removed about
0.012% of the preceding set. The regions vary in difficulty and
overlap, so this percentage gives no reliable estimate of total
work. It does show why another isolated table would tell us little
about feasibility. A way to check the two recursions in large groups,
including their rounding errors, would change that assessment.

A direct transformation of each shorter law faces the obstruction
in [Section 8](comparison.pdf#page=17). Any transformation staying
inside the class with separated odds fails for the three-value
witness. A proposed transfer needs to explain how it leaves that
class or why it only needs a smaller set of input laws.

### What the local arguments prove

[Four corner tests](rectangles.md) give a sufficient local inequality
on a whole rectangle of budgets. The same argument extends a finite
test to an unbounded interval of pass budgets using a supporting
line. These implications and the application to the two infima are
checked in [Lean](anc/Comparison/Timeline.lean). They require functions
satisfying the local tests and a bound on the total charge. Neither
the four-corner lemma nor its application supplies such functions for
the full family. The counts above do not subtract a conditional result.

[The random clock](clock.md) gives a second reduction to a finite
family of inequalities. It uses a lower witness to separate decisions
at which the expected marginal value rises. On these decisions the
sign of the time dependence allows averaging over a finite partition.
[One theorem](anc/Comparison/NoSlack.lean) handles a non-strict
inequality with zero slack. [Another](anc/Comparison/FromClock.lean)
uses the strict stopped-loss estimate. These theorems have hypotheses
about the functions in the comparison. Their proofs do not assert
that the hypotheses hold at every pair. The worked example below
supplies these hypotheses on a particular range. The paper's general
proof uses a different set of estimates.

### Integer tests and the interval in the number of places

The [integer tests](integers.md) check entire intervals, including
the direction and price inequalities at arbitrary real arguments.
The [endpoint argument](capacities.md) shows why the same local
table can be used throughout an interval of capacities.
[The model statement](anc/Comparison/CapacityModel.lean) writes out
the infimum, the actual offline expectation and the separate
suprema over policies with private seeds.

The [worked example](credit.md) proves three comparisons with no
remaining hypothesis about a table. At [the last step](anc/ClockSixtyFiveComparison.lean)
the theorem `checked` verifies the complete integer test. Of the
78 local proofs, nine use the defining test directly and 69 use
[an equivalent faster test](anc/Comparison/FastParcel.lean). The
[initial segment](anc/ClockSixtyFiveStart.lean) and the
[time joins](anc/Comparison/Assemble.lean) are checked separately.

A second [exact calculation](audit/squares.py) dispenses with the
supplied roots and bounds on the time differences. It takes the
maximum over each nonnegative price and direction variable
analytically and checks the result by integer powers. For each
quadratic on a square it tests the four edges and any interior
minimum with positive definite Hessian. At a singular interior
minimum one can move to the boundary along a null direction
without changing the value. This check covered 3,845 parent
intervals and 299,910 squares. It reproduced the exact allowance
in [the price calculation](audit/credit.py). Neither Python script
is an input to Lean.

Two internal readers examined the endpoint argument before the
table was finished. Their arithmetic showed why the original price
bound at 63 and 66 places was too large. [Credit](anc/Comparison/Credit.lean)
excludes the charge on forced decisions. The readers did not check
the completed table, and one review packet had only part of the model.
The build command above reconstructs the full dependency tree.

## Review and credit

The [ORdős entry](https://github.com/ordos-problems/ordos-problems.github.io/blob/main/api/problems/kunit-prophet-iid-monotonicity-in-T.json)
listed the problem as open when checked on 1 January 2027.
The public review of the two-choice result has narrower scope.
[Jiang, Ma and Zhang, Theorem 7](https://arxiv.org/pdf/2205.00588#page=25)
give separate finite characterizations for the actual prophet and the
ex-ante relaxation. [Fang, Theorem 1](https://hexagonmath.org/pdf/2612.00548v1#page=2)
compares two choices to the limit. The
[Evidence Press candidate, Theorem 2](https://github.com/ipitchford/iid-multiunit-prophet-limits/blob/30789207c579d1a873e507fc7b22820056815093/paper.md#thm:general-k-game)
states existence of the fixed-capacity limit and a continuum
minimax formula. It explicitly leaves equality with the infimum
over horizons open. [EDGE Public](https://github.com/LUOLINGc325/EDGE-Public/blob/c436fcbc3bd14225617ca25ab60b2950278678da/papers/iid-multiselection-prophet-minimax/paper.md)
studies the limiting problem and the extremizers. We claim no
priority for existence of the limit or its continuum description.
The proofs in Section 9 use neither manuscript as a premise.
[Kong and Murthy](https://arxiv.org/pdf/2602.18756) analyze asymptotics
under assumptions on a fixed law. For the eventual adjacent result in
reference 12, the saved revision 0935a94 states a lower limit of
$1/100$ for the drop multiplied by the square of the shorter horizon
for each fixed capacity from 2 through 10. Its original GitHub link
returned 404 at the latest check. None of these references is used as
a premise for the all-capacity comparison.

Separate Codex readers examined the model, the deletion, the
enclosures and the new signed comparison. These were internal checks.
They led to the correction above, two missing standalone imports
and clarifications about interior visits and the initial forward mass.

Nazeeh Abdul-Hadi selected the problem and model, directed the
investigation and required the uniform comparison, independent
checks, formalization and reproducible release. OpenAI Codex
developed the arguments and code, wrote the text and performed
the computations and internal reviews.
