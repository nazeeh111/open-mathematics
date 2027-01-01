# Map folding on two and three rows

**Two rows have a cubic test. Adding a third row makes the problem NP-complete.** In both cases the input lists the mountain and valley labels. The question is whether the cells fit in one stack respecting those labels, with no two hinges crossing on the same side of the folded square.

[Try a map](https://nazeeh111.github.io/research/map-folding/) · [Two-row paper](two-rows.pdf) · [Three-row paper](grid-hardness.pdf) · [Lean theorems](lean/MapClassification.lean) · [Joint kernel replay](joint-replay.md)

| Fully labelled grid | Static recognition | Evidence |
| --- | --- | --- |
| 2 × n | $O(n^3)$ time and $O(n^2)$ words on a word RAM | [Proof guide](two-rows.md) · [Executable](lean/CyclicChart.lean) · [Six bits per interval](lean/FlatChart.lean) · [Word operations](lean/RAMExact.lean) |
| 3 × n | NP-complete, even with both seam strings fixed | [Physical statement](lean/PhysicalClassification.lean) · [Reduction and checks](verification.md) |

The two results use the same [physical definition](lean/TwoRows.lean) and [one-tape machines](lean/MachineCompleteness.lean). Lean proves the [cubic bound for a finite-word program](lean/MapClassification.lean) and the [classification for both input encodings](lean/FrameDichotomy.lean). The three-row paper explains how the machine definitions correspond to textbook P and NP.

## Two rows

[![A five-column fold with each rank and all thirteen arches shown on three pages](two-row/figures/pages.png)](https://nazeeh111.github.io/research/map-folding/)

The order shown here folds. But one cannot simply remove a marker from a longer map. In the [interactive example](https://nazeeh111.github.io/research/map-folding/#experiment), try **NENWS** and then **NEWS**. The first folds and the second fails despite passing every local vertex test. [Lean proves both answers](lean/ArticleExamples.lean).

The algorithm records which parts of a walk around the seam can bound a gap. The key saving is that the letters themselves determine the signed balance of the gap. The converse proof chooses a stack with no branching among steps nested at both ends. Its nested pairs recover a successful parse.

The [joint work of Nazeeh Abdul-Hadi, Erik D. Demaine, Ryuhei Uehara and Yushi Uno](https://github.com/edemaine/lean-mapfolding/tree/a8e094c1c2a65634d0bfc2f6332c916cdc3f1342) gives the full classification for fixed and variable heights. Its two-row solver joins strips by Horn inference. The [comparison](two-rows.md#two-algorithms-for-the-same-stack) explains what the interval test shares with that solver and how to translate the input.

[Read the 26-page paper](two-rows.pdf) · [LaTeX](two-rows.tex) · [arXiv source](two-rows-arxiv.tar.gz) · [Offline proof and examples](two-rows-replay.tar.gz) · [Attribution and prior work](two-rows.md#earlier-work-and-credit)

Run the decision and construct a checked stack with Python 3.10 or later from this directory.

```sh
python3 -B two-row/checks/cubic.py 1110101111010 1000010000001
python3 -B two-row/checks/witness.py 1110101111010 --trace
```

The first word is ENWS and succeeds at cuts 7 and 5. The second is NEWS and fails. [The guide](two-rows.md) explains the bit order and the three checks.

## Three rows

The preprint proves that unrestricted static recognition on a fully mountain–valley-labelled $3\times n$ square grid is NP-complete. A polynomial-time algorithm would exist exactly if P = NP. The paper also treats every fixed height of at least three. The extension and other secondary theorems have a different verification scope, detailed in the [review record](review.md).

[Preprint PDF](grid-hardness.pdf) · [LaTeX](grid-hardness.tex) · [arXiv source package](grid-hardness-arxiv.tar.gz) · [Lean theorems](lean/MachineCompleteness.lean) · [Python compiler](reduction/reduce_map.py) · [Lean compiler](lean/CompileGrid.lean) · [Revision 1.0.1](https://github.com/nazeeh111/open-mathematics/releases/tag/map-folding-v1.0.1) · [How to cite](#cite)

## What the two seams transmit

The reduction from 3SAT uses a strip of stamps with comparison tests. It then implements every test by ordinary labeled grid edges. A guard forces corresponding cells of the passes into a common permutation. At an even aligned column the row orders are $P$, its reverse, and $P$ again. The attainable permutations are exactly the feasible strip orders. The orders read at the guards encode exactly the satisfying assignments. One permutation has a polynomial-size description. Choosing a feasible one is NP-hard.

Theorem 7.1 fixes both seam strings and one of the two longitudinal pages for each variable count. The input varies only at pairs of cuts. Each switch exchanges six labels and the all-zero setting folds.

[Theorem 7.4 and Corollary 7.5](grid-hardness.pdf) give a projection from **every language in NP**. Each original input bit occurs as three labels and their three complements. At each input length all six positions per bit are disjoint, both seams and page $H_0$ are fixed, and all other labels are constant. Six changes are optimal for locally admissible maps with fixed seams and mountain counts per row. [Lean statement](lean/PinFamily.lean) · [Value switches](reduction/projection.py) · [Local rule](lean/GridParity.lean) · [Mountain counts](lean/RowWeight.lean)

Proposition 7.6 uses a permutation network to give a smaller fixed family for sparse formulas. Under the sparse satisfiability hypothesis in Section 9.1 there is no deterministic $2^{o(\sqrt n/\log n)}$ algorithm even for this family. [Routing and checks](reduction/routing.py)

Theorem 8.1 proves hardness even when three additional certificates are given together. One order respects every label and has a single bottom-row hinge involved in every crossing. Its two-row restrictions agree on the entire middle row. A second order folds the map after changing three labels along one cut. Folds of the first and last $n-30$ columns agree on all $n-60$ common columns. Even when the full map folds, no solution extends the common order in these examples.

Theorem 8.3 gives a different construction with just two crossing pairs. Both involve the two bottom corners. Deleting either corner gives a fold and the two orders agree on all $3n-2$ common cells. Every proper contiguous rectangle folds. Theorem 8.5 shows that deciding whether a grid is nonfoldable with all proper rectangles foldable is DP-complete. The same classification holds for [minimal forbidden column patterns](minimal-factors.md).

For arbitrary maps the two strip orders together leave at most $n^2$ outer-row comparisons to choose. Proposition 5.5 describes the extensions by a polynomial-size Boolean formula. Theorem 9.1 gives exponential lower bounds for representing attainable comparison vectors by decomposable circuits, even on maps with constant seams.

Proposition 10.1 gives logarithmic-space reductions in both directions between the explicit map problem and 3SAT. Lean checks polynomial cost bounds for a fixed reduction and a fixed verifier with access to the input length and single bits. The binary compiler handles every input string, including malformed encodings. Proposition 10.2 gives a second proof starting from an arbitrary polynomially clocked nondeterministic machine. The equivalence of Lean's one-tape machine model with standard NP is a written argument.

The [replay guide](verification.md) distinguishes the kernel proofs, written complexity arguments and physical experiments. `PYTHON_ONLY=1 sh verify-grid.sh` checks the tables, 41 refutations and original fixtures without a SAT solver. `sh verify-grid.sh` includes the Lean 4.19.0 build, the reverse translation to three-literal SAT and an audit of 279 theorem dependencies. Every proof module is also checked for admissions and unexpected axioms, including dependencies of theorems outside the transcript. `sh verify-long.sh` checks four expanded examples. To build the preprint, unpack the archive in a clean directory and run `tectonic grid-hardness.tex` or repeat `pdflatex grid-hardness.tex` until the references stabilize. The bibliography is in the source and the verification files are under `anc/`.

The [review record](review.md) documents Nazeeh Abdul-Hadi’s contributions, the independent AI checks and the corrections they prompted. The preprint has not undergone human peer review.

## Corrections of 20 December 2026

Lemma 4.4 now specifies that both paths alternate between the **same two matching pages**. The application uses the two longitudinal pages. In Theorem 3.1 the proof now skips zero-weight source vectors before allocating any nodes. On a page switch it also skips a zero point evaluation. Both checks were already in the implementation. Neither change alters the results or the software.

The companion abstract in the original `map-folding-v1.0.0` source tree incorrectly said that unrestricted recognition remained open. The separate counting release had already removed that sentence. The revised paper cites the three-row NP-completeness proof. See the [tagged revision of the companion](https://github.com/nazeeh111/open-mathematics/releases/tag/three-row-map-folds-v1.0.1).

Bern and Hayes’s [1996 proof](https://www.osti.gov/biblio/416799) for general crease patterns contained errors. Akitaya, Cheung, Demaine, Horiyama, Hull, Ku, Tachi and Uehara identified the faulty 45° crossover and the incorrect seven-layer bound in [*Box Pleating Is Hard*, §3](https://erikdemaine.org/papers/BoxPleatingHard_JCDCGG2015full/paper.pdf#page=5). [Their paper](https://erikdemaine.org/papers/BoxPleatingHard_JCDCGG2015full/) gives corrected hardness proofs for assigned and unassigned patterns using box pleating. The three-row reduction uses a fully creased square grid with every mountain or valley prescribed.

## Earlier results and exact algorithms

[PR 11 on crossing moments](https://github.com/nazeeh111/open-mathematics/pull/11) predates the three-row hardness proof. The open-status sentence there describes the question on 3 December 2026. The [later preprint](grid-hardness.pdf) resolves it.

The notes below record the investigation leading to the reduction. Statements about open recognition in earlier dated files describe the status at the time of writing.

> **Status (INV-008, cleared with scope).** In an author preprint, Nazeeh Abdul-Hadi gives an algorithm that counts the flat-folded states of a fully labelled 3×n map, and finds one, in time polynomial in n, the number of hinge-order ideals, and a parameter bounding the second-largest number of pending stack orders per page. Constructions show that the freedom to change which page is stored implicitly matters, and that some grids with polynomially many ideals need exponential context-free grammars for their layer orders. Lean covers only local stack operations, not the main theorem. Not peer reviewed.

[Counting three-row map folds by changing the implicit stack](changing-page.pdf) gives an exact count and a witness in time polynomial in the width, number of hinge-order ideals and maximum second-largest pending-order count. One page at a time can have exponentially many orders. A second construction makes both seams carry independent orders at the same cut, even with only eight chains covering the hinge order. This excludes polynomial-size context-free grammars for all layer orders on those inputs. That representation bound alone does not classify recognition.

[LaTeX](changing-page.tex) · [arXiv source archive](changing-page-arxiv.tar.gz) · [Algorithm and proofs](changing-page.md) · [Python counter](changing_page.py) · [Checks](check_changing_page.py) · [Lean scope](lean/ChangingPage.lean)

Run `python3 check_changing_page.py` from this directory. The checks include the [PR 11](https://github.com/nazeeh111/open-mathematics/pull/11) equal-moment fixtures, independent permutation counts, and all prefix and suffix combinations in the selected families at arm lengths 2, 4 and 6. To rebuild the preprint, unpack the archive in a clean directory and run `pdflatex changing-page.tex` twice or `tectonic changing-page.tex`. The archive contains the single source with its bibliography. Both revised PDFs were built directly with pdfLaTeX from clean extractions of their source packages. The two Lean modules verify local stack operations and their weighted identities. The full algorithm and asymptotic results have written proofs.

Given only the MV labels, recognition and witness construction take polynomial time in the width and the numbers of topological orders of the two strip hinge graphs. These counts may grow exponentially. A uniform horizontal seam also admits polynomial-time recognition. [Algorithm, proof and exhaustive checks](gap-runs.md) General inputs admit an exact search in $O^*(45.845^n)$ time and $O(n)$ working bits by encoding the three longitudinal paths. [Proof, numerical source and independent elementary bound](longitudinal-code.md) Two counterexamples identify information lost by a decomposition into overlapping strips.

Spatial decomposition gives $2^{O(\sqrt m)}\operatorname{poly}(n)$ recognition for $m$ incomparable cell pairs. A weighted matching of distant unresolved hinge pairs can give a smaller exponent. [Proof, marked-order encoding and executable recognizer](spatial-conflicts.md)

A complete matching page can be scheduled in polynomial time under arbitrary prescribed comparisons. This yields an exact $4^c\operatorname{poly}(n)$ recognizer when $c$ counts potential crossing pairs outside the chosen page. Independent two-comparison consequences of the four whole pages still miss a certified nofold. [Proof, parameter bounds and certificates](page-shell.md)

An unknown middle-row order with at most $r$ physical runs after $k$ omissions can be tested in $n2^{O(r+k+t)}$ time, with $t$ the number of equal-sign triple centers. A linear-time count of splittable middle hinges supplies an input-only bound. [Proof, algorithms and sharp subsequence obstruction](middle-runs.md)

Recognition takes $n2^{O(h+t)}$ time when $h$ middle cells are omitted from a longest physically monotone forced chain and $t$ columns center equal-sign triples on the directed seams. Both parameters are computed from the labels in linear time. [Algorithm, proof and verification](damaged-spine.md)

When the middle arrows point right and both directed seam sign strings have runs of length at most two, recognition takes linear time. [Structural proof and finite-state algorithm](short-seam-runs.md)

Even with a forced increasing middle row, six columns per coordinate encode set disjointness between independently labeled strips. Deterministic strip summaries need exponentially many distinct values. [Construction, proof and Lean-checked block](row-disjointness.md)

At a physical midpoint cut, some foldable inputs force linearly many switches between the two halves in every valid layer order. This holds even with a uniform seam. A compact description of a gluing proves the lower bound by exchanging halves of equality instances. [Proof, construction and checks](run-gluing.md)

There are exponentially many distinct minimal forbidden contiguous column patterns at a single width, even with a uniform seam. The explicit family rules out a polynomial-size catalogue of literal forbidden factors. [Construction and verification](minimal-factors.md)

Four independent bits can be read from layer comparisons at both ends of a strip with an arbitrarily long spacer. All sixteen choices occur and every fold agrees at the ends. That construction supplies fixed-capacity copying. The new hardness proof uses a common permutation to handle an unbounded number of tests. [Proof and reproducible constructions](register-copy.md)

Fixed MV labels can enforce arbitrarily many independent three-literal clauses on single-column layer comparisons. With one additional permutation matching comparison bits across the midpoint, recognition is NP-complete even for a fixed crease pattern at each constructed width. That result used external matching data. The reduction above uses only the crease labels. [Physical constructions, proof and reduction](column-logic.md)

A fully labeled grid can copy an unbounded number of independent choices. For every $k$, a grid of width $26k+4$ forces exact agreement on $k$ seven-state registers between its halves and admits all $7^k$ choices. For even $k$, the same choices can be read on any number of consecutive passes. Seven LRAT-checked obligations certify the induction used to exclude mismatches. [Construction, proof and replay instructions](mirror-register.md)

The labels also support independently selected resets. In any chosen subset of odd-numbered frames of an even-length bank, the right readout replaces $(x,y,z)$ by $(x,y,0)$ while every other comparison is copied. All legal inputs still occur. [Exact theorem, witnesses and replay](programmable-resets.md)

Two consecutive clause frames can also impose a joint condition on their two triples. One 26-column map admits exactly the 40 pairs satisfying $(b\ne c)\lor(v\ne w)$, where $(a,b,c)$ and $(u,v,w)$ are its readouts. Both triples retain all seven individual states. [Exact relations and folding witnesses](paired-clause.md) In a separate test of 144 symmetric caps on two predicate cores, every cap either loses a required input or allows the copied parity bits to disagree. [Cap census](paired-clause.md#trying-symmetric-exterior-caps)

At even widths, a partial order whose every linear extension is a valid fold has exactly one extension on the cells. A family of width $n=8t$ requires at least $2^{n/4}$ partial orders to represent all folds, even with auxiliary elements. [Swap criterion, lower bound and explicit construction](poset-cover.md)

The readouts of three consecutive passes also give an exponential lower bound on the size of a context-free grammar generating precisely those readouts. More passes give the same qualitative barrier for tuple grammars of fixed fan-out and rank. [Counting proof, readout check and Lean scope](readout-grammars.md)

An isolated-pin family at arbitrary width has a linear-time test and witness construction. All pins must name the same outer row, and the boundaries between adjacent ordinary columns must form one interval or be absent. Opposite terminal choices give minimal unfoldable inputs of every odd width at least five, with one exceptional label on each seam, an acyclic hinge graph and a common middle-row order in the two strips. [Classification, construction and Lean lemmas](pin-language.md)

An unrestricted input with $k$ columns outside a longest interval where each row has a fixed longitudinal direction reduces in linear time to width at most $13k+29$, after checking local parity. A run with a forced total order has the sharper $4k+3$ bound when $k$ counts its outside columns. This gives fixed-parameter recognition and polynomial time for $k=O(\log n)$. [General reduction](monotone-kernel.md) · [Forced-order case](run-kernel.md)

If every column is ordered $A<B<C$ or $C<B<A$, all locally valid longitudinal completions fold exactly for the orientation profiles whose changes occupy one interval (possibly empty). Those inputs have a linear-time witness construction. Every other profile admits an explicit acyclic nonfoldable completion. [Universal orientation theorem](orientation-profiles.md)

For a run of identically oriented columns bracketed by opposite orientations, cancellation in the middle-row direction word gives an explicit sufficient folding condition. [Construction and limits of erasure](two-cap-reduction.md)

A thirteen-column grid has a half-integral signed LP solution and two strip folds with the same middle order, yet has no full fold. A different unfoldable grid admits zero mean signed crossings for an equal mixture of two actual topological orders, and for equal-weight lists of every size at least two. [Signed LP example](signed-lp.md) · [Balanced-order certificates and Lean proofs](balanced-cancellation.md)

The comparison hull of actual folds has worst-case extension complexity $2^{\Theta(n)}$. Optimizing a supplied layer-comparison score over actual folds is NP-hard even on fixed grids with uniform seams. [Construction and proof](fold-correlation.md) A separate reduction treats weighted signed crossings over all hinge-respecting orders. [Signed-score optimization](signed-pricing.md)

If the fractional comparisons arise from ordered groups of tied cells, a checkerboard tie-break always constructs a valid stack. Searching four noncrossing matchings on at most $k$ groups gives a decision algorithm for these certificates in $81^k$ times a polynomial in the input size and $k$. [Rounding theorem, Lean scope and algorithm](weak-order.md) A separate parity test decides membership of a supplied half-integral point in the genuine fold hull when its half comparisons contain no triangle. [Midpoint theorem](half-hull.md)

## Problem and literature check

The input consists of three rows of $n\ge1$ unit squares with one mountain or valley label on each of the $5n-3$ internal unit segments. Every crease folds through 180 degrees. The question is existence of a static flat state with no self-crossing. Eppstein explicitly identified the three-row case as open in the 26 October 2026 ACM at UCI talk. The [12 December status check](verification.md#status-and-prior-work) found no prior resolution of this exact model. [Eppstein, *Computational Complexities of Folding*, slide “Grid dimension is the wrong parameter”](https://ics.uci.edu/~eppstein/pubs/ACM-UCI-2026.pdf)

Morgan's thesis presents the $O(n^9)$ algorithm for two rows, credited to [Demaine, Liu and Morgan](https://courses.csail.mit.edu/6.849/fall20/lectures/L01.pdf#page=9), and a general algorithm parameterized by the entropy of the order constraints. Simple-fold recognition has polynomial algorithms, while upward book embedding with four arbitrary matching pages is NP-hard. Neither result settles this fixed grid with its prescribed pages. Research on random locally foldable assignments estimates probabilities of global foldability. [Morgan, §§1.1.3, 4 and 6](https://erikdemaine.org/theses/tmorgan.pdf) · [Arkin et al.](https://erikdemaine.org/papers/MapFolding/) · [Akitaya et al.](https://arxiv.org/abs/1708.06730) · [Hull, Michelen and Yap](https://arxiv.org/abs/2502.04279)

Da Lozzo, Frati and Rutter also proved NP-completeness for upward book embedding with two prescribed pages on general digraphs. Their algorithm for a prescribed planar embedding and their hardness reduction use a different input from the four fixed parity matchings of a rectangular grid. [SoCG 2026, *Upward Book Embeddings of Partitioned Digraphs*](https://doi.org/10.4230/LIPIcs.SoCG.2026.36)

### The layer-order model

Number cells from zero in row-major order and fix the orientation of the first square. All cells cover the same square. A crease prescribes a lower and an upper cell. On an eastward or downward step from a cell of even checkerboard parity, a mountain places that cell below its neighbor and a valley above. Odd parity reverses the rule. Hinges between columns occupy two opposite sides of the folded square, alternating with column parity. Hinges between rows occupy the other two sides. Each side is a matching.

A total order realizes the assignment precisely when it respects the directed hinges and no two intervals on the same side have alternating endpoints. This is the geometric characterization used throughout. Morgan gives the quadratic verifier and the resulting NP upper bound. [Morgan, §1.1.3](https://erikdemaine.org/theses/tmorgan.pdf#page=10)

## What the two strips lose

Test the upper and lower two-row strips, asking additionally for witnesses that induce **the same total order on the middle row**. Every full folding passes by restriction. The converse first fails at $n=4$.

| Columns | Foldable labelings | Pass the strip test | False positives |
| ---: | ---: | ---: | ---: |
| 1 | 4 | 4 | 0 |
| 2 | 32 | 32 | 0 |
| 3 | 252 | 252 | 0 |
| 4 | 1,948 | 1,952 | 4 |

Here is one of the four. Between successive columns, read the hinge labels from left to right separately for each row. The three strings are **VMM, MVM, MMV**. Between successive rows, the two left-to-right strings are **MMMV, VMMM**. Consecutive cells in the following sequence share a directed hinge, so all twelve ranks are forced:

```text
2  3  7  11  10  6  5  1  0  4  8  9
```

Deleting the bottom row gives a valid upper strip order. Deleting the top row gives a valid lower strip order. Both give middle order $7,6,5,4$. In the full sequence $2<10<1<9$. The hinges $(2,1)$ and $(10,9)$ both lie between columns 1 and 2, hence on the same side. They cross. The Lean proof checks both restrictions and excludes every possible full order.

The census generates all noncrossing orders by appending a cell at a time. The first endpoint of a hinge pushes its partner onto that side's stack. The second endpoint must close the most recently opened hinge on that side, since closing an older one creates an alternation. Conversely, any alternation violates this rule at its first closing endpoint. Enumerating all successful permutations therefore covers every feasible labeling via its adjacent-cell comparisons. Grouping strip orders by the middle permutation computes the “Pass the strip test” counts. [Census implementation](strip_join.py)

## Propagating every comparison on four endpoints

First reject any violation of Maekawa’s local condition (each interior vertex has one or three mountain creases). Start the order propagation with the hinge directions. Take transitive closure. For two same-side directed hinges $(a,b),(c,d)$, the only allowed relative orders are $abcd,cdab,acdb,cabd$. Discard orders incompatible with known comparisons and add every comparison common to the survivors. Reject a cycle or an empty list and repeat to a fixed point. Every addition holds in every valid completion. At most $\binom{3n}{2}$ comparisons can be added before termination or contradiction in an acyclic run. Each round takes polynomial time. This implements local order reasoning of the kind proposed in Morgan §6.1.

The fixed point accepts an unfoldable $3\times6$ instance, **even when combined with the shared-middle-order strip test**. Its labels are encoded below, with 0 for mountain and 1 for valley. Visit cells in row-major order, recording first the east hinge and then the south hinge whenever present.

```text
001010000111101000010000110
```

Propagation stops with 97 strict comparisons. Each strip admits six valid orders, with exactly one common middle permutation. One pair of witnesses, in original cell IDs, is

```text
upper    9 10  4  5 11  3  0  6  7  1  2  8
lower    9 15 16 10 11 17 14  6 12 13  7  8
```

Every total order compares cells 0 and 3. Propagation rejects after adding $0<3$ and rejects after adding $3<0$. Soundness in both branches proves unfoldability. A second check enumerates all topological orders, pruning as soon as all four endpoints of a crossing have appeared. It finds zero valid full orders. Exhaustive enumeration gives no false positive for propagation for $1\le n\le5$, so six is the smallest length for this propagation test preceded by the local check, with or without the strip filter. The C++ search tries every locally admissible labeling at these lengths. Each elementary four-cell block must have odd mountain count by Maekawa. Choosing every between-row label and the top row's between-column labels freely determines each lower row's between-column labels in turn. These $3n-1$ free bits cover all locally admissible assignments. [C++ search](search_closure.cpp) · [Propagation and exact branching](closure.py) · [Two-branch and independent order checks](obstruction.py)

## Positive results and limits

- A locally valid assignment with a uniform label on either horizontal seam reduces exactly to its other two rows. Using the [two-row interval test](two-rows.pdf), this gives a cubic algorithm. Boundary deletion also yields a linear preprocessing scan. Requiring all columns to be consecutive blocks in the layer order gives a subclass recognizable and constructible in $O(n)$. [Algorithm and proofs](algorithm.md)
- One explicit family has at least $2^{n/7}$ different middle-row orders for a single assignment. Another has a unique valid order that leaves $n$ hinges simultaneously open on one side. These examples identify costs of explicit enumeration and uncompressed stacks. [Order family](algorithm.md) · [Depth and padding lemmas](hardness.md)
- A padding reduction transfers hardness from a fixed width to larger widths. The earlier analysis explains why the arbitrary-graph four-page theorem alone did not give hardness on the prescribed grid. The new proof builds its own comparison tests. [Reduction analysis](hardness.md)

### Exact search and combining two strips

For arbitrary labels, inserting whole columns gives a polynomial-space exact algorithm with worst-case time $O^*(432^n)$. The proof encodes a feasible prefix by its middle-row order, its sequence of row identities, and one bit per outer layer. [Time bound and executable solver](general-bound.md)

When both strip hinge graphs have unique topological orders, a full witness can be found or ruled out in $O(n^2)$ time. Outer cells then occupy monotone intervals of columns within the gaps between middle layers. Each gap has at most four cells relevant to choices in other gaps, and those shared choices form a subgraph of a path. Already at $n=3$, thirty foldable assignments have no witness with the required interval structure. [Merge theorem, implementation and census](forced-strips.md)

For arbitrary prescribed strip orders, Boolean clauses characterize which shuffles avoid crossings. A six-column example needs the ternary clauses. Some feasible pairs of strip orders force arbitrarily many alternations of the two outer rows within one gap. Prescribing only mountain–valley labels leaves the strip orders free. [Shuffle constraints](shuffle-constraints.md) · [Unbounded-switch construction](gap_switches.md)

### Tight one-pass memory bound

A family of fully labeled three-row maps folds exactly when two encoded sets are disjoint. Any bounded-error algorithm using $p$ left-to-right passes needs $\Omega(n/p)$ bits of state. In particular a constant number of passes requires linear memory even with a uniform seam. A deterministic algorithm can buffer the input and enumerate succinct layer certificates using $O(n)$ total working bits and $O^*(432^n)$ time. These results settle the one-pass space cost. The new preprint separately classifies random-access recognition. [Reduction and lower bound](streaming.md) · [Linear-bit upper bound](succinct.md)

### How much freedom can a fixed pattern give its marked layers?

One fixed assignment on $4k^2-3$ columns realizes every permutation of $k$ designated cells in the middle row. A crossing-number argument gives a matching $\Omega(k^2)$ lower bound on the number of columns, even if the labels can vary between orders. A separate five-column assignment enforces one betweenness constraint in every fold. A fixed spacer can synchronize the complete local states of arbitrarily many copies in a line. A reduction from arbitrary Betweenness still needs to route several independent choices into shared tests. [Permutation construction](universal-order.md) · [Quadratic lower bound](order-lower.md) · [Betweenness test](betweenness.md) · [Limitation on wiring tests](hardness.md#a-limitation-of-wiring-betweenness-by-physical-adjacency)

### Propagating a three-valued choice

For every $k\ge1$, a fixed $3\times(6k-1)$ pattern has exactly three full layer orders. Choosing the complete state of any one five-column block determines the entire stack. The proof uses an exhaustive two-block table, three explicit templates and a compression argument that reduces verification at all lengths to chains of at most eight blocks. A reflected two-block construction can also enforce opposite binary terminal orientations. [Synchronization theorem](synchronization.md) · [Connector census and limits](copy-search.md)

### Which seam patterns allow row deletion?

A seam is universally removable exactly when its mountain–valley labels are constant or strictly alternating. Every other seam spelling has a locally valid completion for which both two-row strips fold separately but the full grid contains a directed cycle. A five-stamp counterexample also rules out implementing a maximum crease-width bound in general merely by adding two rows at the same columns and preserving precisely the allowed row orders. [Deletion theorem](seam-deletion.md) · [Capacity obstruction and its limits](capacity.md)

### General paired-strip algorithm and failed shortcuts

For any two prescribed valid strip orders, choosing the cuts where the third row is inserted yields a binary constraint problem on a planar graph. Balanced separators give an exact $2^{O(\sqrt n\log n)}$ merge algorithm. Enumerating compatible strip-order pairs and counting their transverse opening and closing runs gives $(729/4)^{n+o(n)}$ time and polynomial space for unrestricted recognition. [Merge criterion and proof](cut-merge.md) · [General bound and executable solver](pair-bound.md)

Testing both directions of every undecided cell comparison and retaining their shared consequences is still insufficient at thirteen columns. Separately, a foldable three-column example has no upward two-page embedding under any reassignment of its hinges, which rules out a direct application of the two-page book-embedding algorithm. [Comparison obstruction](split-closure.md) · [Page obstructions](page-compression.md)

## Reproduction and formal scope

From this directory run the following commands with Python 3.10+, a C++20 compiler and Lean 4.19.0. All computations are local and use the standard libraries.

```sh
python3 strip_join.py 1 2 3 4
python3 obstruction.py
python3 check_merge.py
python3 cut_merge.py 1 2 3 4
python3 run_gluing.py
python3 longitudinal_code.py --census
python3 hamiltonian_trace.py
python3 register_copy.py
python3 register_distance.py
python3 mirror_shell.py
python3 register_four_distance.py --base-only
mkdir -p lean/.build
c++ -O3 -std=c++17 register_four_cutoff.cpp -o lean/.build/register_four_cutoff
python3 register_four_distance.py --cutoff-data | lean/.build/register_four_cutoff
python3 coupled_gate.py
python3 column_logic.py
python3 clause_bank.py --check
python3 column_equalities.py --check
python3 ac_fixture.py
python3 cut_extrema.py
python3 pair_solver.py 6 001010000111101000010000110
python3 page_compression.py
python3 gap_switches.py
python3 universal_order.py --check-through 6
python3 betweenness.py
python3 sync_chain.py
python3 seam_deletion.py --check-through 8
python3 capacity_filter.py
python3 closure.py 6 --bits 001010000111101000010000110
c++ -std=c++20 -O2 search_closure.cpp -o search_closure
./search_closure 13 --probe 10001001011010011000010110110101001001001000010101000101101101 0 9
for n in 1 2 3 4 5 6; do ./search_closure "$n" all; done
cd lean
mkdir -p .build
lean -o .build/ChangingPage.olean ChangingPage.lean
LEAN_PATH=.build lean ChangingPageCheck.lean
lean -o .build/MapFolding.olean MapFolding.lean
LEAN_PATH=.build lean -o .build/PropagationObstruction.olean PropagationObstruction.lean
LEAN_PATH=.build lean -o .build/OrderCNF.olean OrderCNF.lean
lean -o .build/SignedHinges.olean SignedHinges.lean
LEAN_PATH=.build lean -o .build/BalancedGapWitness.olean BalancedGapWitness.lean
LEAN_PATH=.build lean -o .build/BalancedGapNoFold.olean BalancedGapNoFold.lean
lean -o .build/FoldCorrelation.olean FoldCorrelation.lean
LEAN_PATH=.build lean -o .build/HalfHull.olean HalfHull.lean
LEAN_PATH=.build lean -o .build/SignedGapWitness.olean SignedGapWitness.lean
LEAN_PATH=.build lean -o .build/SignedGapNoFold.olean SignedGapNoFold.lean
lean -o .build/WeakOrderLift.olean WeakOrderLift.lean
LEAN_PATH=.build lean -o .build/WeakOrderGrid.olean WeakOrderGrid.lean
LEAN_PATH=.build lean -o .build/RowDisjointness.olean RowDisjointness.lean
lean -o .build/DamagedSpine.olean DamagedSpine.lean
lean -o .build/ShortSeamRuns.olean ShortSeamRuns.lean
lean -o .build/GapRuns.olean GapRuns.lean
lean -o .build/GapMerge.olean GapMerge.lean
lean -o .build/StreamEquality.olean StreamEquality.lean
lean -o .build/UniversalOrder.olean UniversalOrder.lean
lean -o .build/CopyCompression.olean CopyCompression.lean
lean -o .build/AlternatingSeam.olean AlternatingSeam.lean
lean -o .build/StripCuts.olean StripCuts.lean
lean -o .build/CutExtrema.olean CutExtrema.lean
lean -o .build/RunGluing.olean RunGluing.lean
lean -o .build/MinimalFactors.olean MinimalFactors.lean
lean -o .build/LongitudinalCode.olean LongitudinalCode.lean
lean -o .build/RegisterCopy.olean RegisterCopy.lean
LEAN_PATH=.build lean -o .build/ColumnLogic.olean ColumnLogic.lean
LEAN_PATH=.build lean -o .build/ClauseBank.olean ClauseBank.lean
lean -o .build/MidpointMatching.olean MidpointMatching.lean
LEAN_PATH=.build lean -o .build/CappedMirror.olean CappedMirror.lean
lean -o .build/CheckGuardLRAT.olean CheckGuardLRAT.lean
lean -o .build/RunKernel.olean RunKernel.lean
LEAN_PATH=.build lean -o .build/MonotonePackets.olean MonotonePackets.lean
lean -o .build/RemotePin.olean RemotePin.lean
LEAN_PATH=.build lean -o .build/PhysicalRemotePin.olean PhysicalRemotePin.lean
lean -o .build/ReadoutGrammar.olean ReadoutGrammar.lean
lean -o .build/MatchingRigidity.olean MatchingRigidity.lean
lean -o .build/ResetSplice.olean ResetSplice.lean
lean -o .build/AsymmetricCapped.olean AsymmetricCapped.lean
LEAN_PATH=.build lean -o .build/MiddleSubsequence.olean MiddleSubsequence.lean
lean -o .build/PagePeeling.olean PagePeeling.lean
LEAN_PATH=.build lean -o .build/PageSupport.olean PageSupport.lean
LEAN_PATH=.build lean -o .build/PagePairNoFold.olean PagePairNoFold.lean
LEAN_PATH=.build lean -o .build/PagePairSupport.olean PagePairSupport.lean
lean -o .build/SpatialLocality.olean SpatialLocality.lean
lean -o .build/SpatialAmalgamation.olean SpatialAmalgamation.lean
LEAN_PATH=.build lean Audit.lean
```

For lengths 1 through 5 the C++ run respectively accepts 4, 32, 252, 1948, and 14496 locally valid assignments and confirms a witness for each. At length 6 it stops at the displayed counterexample. For independent exact branching, the Python solver orders cells by decreasing successor count in the closed partial order. Strict comparisons strictly decrease that count. If this extension crosses, each valid completion must take one of the four locally allowed orders for the offending hinges. Branching over these orders adds at least one new comparison in every surviving child, so recursion is finite. The search may take exponential time.

Lean checks the equivalence of the executable rank checker with the existence of a strict noncrossing total layer order, for every three-row assignment. It verifies the two strip restrictions and impossibility of a full stack for both the $3\times4$ and $3\times6$ examples. For the six-column pattern Lean also checks a 97-comparison irreflexive, transitive relation containing the input arrows, with a surviving local order for each pair and all their common consequences already present. This certificate bounds propagation from above: starting with a subset leaves at least the same options, so each newly forced comparison lies in the certificate. The Python run computes the fixed point from below. The Lean axiom audit for the checker equivalence, both impossibility proofs and the stability certificate lists only standard logical foundations (`propext`, `Classical.choice`, `Quot.sound`). Lean also checks the local lattice-turn lemma for two shuffled chains. The complete quadratic algorithm, its inter-gap compatibility proof, and the singly exponential bound are established in the written arguments. The geometric characterization connecting layers to paper is taken from the cited literature. The [new reduction](lean/ThreeRowReduction.lean) treats the general three-row question. [Rank checker and four-column proof](lean/MapFolding.lean) · [Six-column proof](lean/PropagationObstruction.lean)

For a prescribed pair of nine-column strip orders, some interior cut is necessary even after arc-consistency pruning. Lean separately computes the surviving domains, checks the full witness, and rules out assignments using only their extrema. [Argument and reproduction](cut-merge.md#restricting-every-cut-to-its-least-or-greatest-surviving-value) · [Lean certificate](lean/CutExtrema.lean)

## Cite

### Two rows

```bibtex
@misc{AbdulHadi2026TwoRows,
  author = {Nazeeh Abdul-Hadi},
  title = {A cubic algorithm for two-row map folding},
  year = {2026},
  note = {Research preprint, 31 December 2026, revised 1 January 2027},
  url = {https://github.com/nazeeh111/open-mathematics/blob/main/problems/09-map-folding/two-rows.pdf}
}
```

### Three rows

For the revision with the clarified hypothesis use the [1.0.1 tag](https://github.com/nazeeh111/open-mathematics/releases/tag/map-folding-v1.0.1). The [original PDF](https://github.com/nazeeh111/open-mathematics/blob/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/09-map-folding/grid-hardness.pdf) is preserved with its archival citation.

```bibtex
@misc{AbdulHadi2026MapFoldingRevised,
  author       = {Nazeeh Abdul-Hadi},
  title        = {Flat foldability of three-row maps is {NP}-complete},
  year         = {2026},
  howpublished = {Preprint, revision 1.0.1, 20 December},
  url          = {https://github.com/nazeeh111/open-mathematics/releases/tag/map-folding-v1.0.1}
}
```

### Original version

```bibtex
@misc{AbdulHadi2026MapFolding,
  author       = {Nazeeh Abdul-Hadi},
  title        = {Flat foldability of three-row maps is NP-complete},
  year         = {2026},
  howpublished = {Unrefereed preprint, GitHub repository nazeeh111/open-mathematics, commit a74b35411980e7a84a0ff5a30eed9ea5ec312ae7},
  url          = {https://github.com/nazeeh111/open-mathematics/tree/a74b35411980e7a84a0ff5a30eed9ea5ec312ae7/problems/09-map-folding},
  note         = {Software Heritage: swh:1:dir:9b8cf654f7898bf5d51ae1b97b8d75a7c4f1fbd6;origin=https://github.com/nazeeh111/open-mathematics;anchor=swh:1:rev:bfb5c3c5485b08bee48c68d0f61a86b1cf41222d;path=/problems/09-map-folding/}
}
```
