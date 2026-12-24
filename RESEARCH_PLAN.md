# Research source plan

Prepared 29 November 2026. Companion to `Research_Goals_Complete.md`.

This file supplies the descriptions, exact targets, binding definitions, resolution criteria and primary references. It is reference material for the goals, not another research task. Goal 00 stores the relevant section in each repository as `RESEARCH_PLAN.md`.

**Provenance:** These targets and source links are carried forward from the supplied research goals. This is a statement-and-scope plan, not a new verification that every problem remains open. Each executable goal requires a current status check. The original plan checked the conventions for mathematics 12 and 13. Entries 40–42 include dated source reviews. A lack of a found solution would not establish that nobody else is working on a problem.

The listed result folders are defaults for new work. Existing folders containing the same investigation should be preserved and linked instead. Setup only stores the plans/goals and indexes; it need not create empty research folders.

## Mathematics — nazeeh111/open-mathematics

The index covers 41 numbered questions and eight unnumbered questions. [20 · Research engine](#m20) is a separate methods project. The [eight prior investigations](#prior-work) retain their original statements and research records.

| ID | Research target | Default result folder |
| --- | --- | --- |
| [01](#m01) | Minimum base for relation algebra 61_65 | [Resolved · 21-point representation](problems/01-relation-algebra-61-65/) |
| [02](#m02) | Binary avoidability of ABCDADC.CDADCBA | [Resolved · index 2](problems/02-formula-avoidability/) |
| [03](#m03) | Five-cut tangram avoidance | [Resolved · t(5) = 5](problems/03-five-cut-tangrams/) |
| [05](#m05) | The 2n−2 state-avoidance bound | [Disproved · superlinear state avoidance](problems/05-state-avoidance/) |
| [06](#m06) | Extremal total H1 persistence | [Counterexample · 520 versus 519 on 12 vertices](problems/06-extremal-persistence/) |
| [08](#m08) | Order of the universal four-involution group | [Resolved in preprint · order $2^{268}$](problems/08-universal-involution-group/) |
| [09](#m09) | Complexity of 3×n map folding | [Resolved · NP-complete](problems/09-map-folding/) |
| [10](#m10) | A new binary aperiodic Golay length | [Paused · classified through 169 · finite descent](problems/10-golay-pairs/) |
| [12](#m12) | LOCC discrimination of three maximally entangled states | [Resolved · at most three classical messages](problems/12-locc-triples/) |
| [14](#m14) | NP membership of pallet loading | [Partial · matched intervals, sample order and strip bounds](problems/14-pallet-loading/) |
| [15](#m15) | Two generators preserving group exponent | [Negative · exponent 240, pair maximum 120](problems/15-two-generator-exponent/) |
| [16](#m16) | Hamiltonian tetrahedralizations | `problems/16-hamiltonian-tetrahedralization` |
| [18](#m18) | Qubit minimum-output-entropy additivity | `problems/18-qubit-entropy-additivity` |
| [19](#m19) | Efficient convex tiles for the integer lattice | [Proof and verification](problems/19-integer-lattice-tiles/) |
| [21](#m21) | Hebbian learning stability | `problems/21-hebbian-learning-stability` |
| [22](#m22) | Multi-unit prophet inequality | [Adjacent-horizon results · open PR #1](https://github.com/nazeeh111/open-mathematics/pull/1) |
| [23](#m23) | Polynomial-time proper learning of decision trees | [Prior resolution, SAT, overlap and dimension results](problems/23-decision-tree-learning/) |
| [24](#m24) | P versus NP | [Open · robust retrieval bounds](problems/24-p-vs-np/) |
| [27](#m27) | Alon–Jaeger–Tarsi nowhere-zero vector conjecture | [Partial results](problems/27-alon-jaeger-tarsi/) |
| [28](#m28) | Catch-Up optimal draw | — |
| [29](#m29) | Minimum modulus for unique multiset sums | [Verified prior resolution · Renneson](problems/29-minimum-modulus/) |
| [30](#m30) | Latin-square imbalance at orders 1 modulo 3 | [Open · investigation paused](problems/30-latin-square-imbalance/) · [Consolidated paper](problems/30-latin-square-imbalance/symmetries/symmetries.pdf) · [Verification and credits](problems/30-latin-square-imbalance/symmetries/) |
| [31](#m31) | The real 6×3 Goreinov–Tyrtyshnikov–Zamarashkin problem | [Lean-verified · sharp bound and equality](problems/31-real-gtz/) |
| [32](#m32) | Morley tetrahedra with four equal cross edges | — |
| [33](#m33) | Four-color bound for 2-homogeneous cubic graphs | — |
| [34](#m34) | Vertex deletion and 1-isolation in triangle-free cubic graphs | — |
| [35](#m35) | Broom maximizers in ornamentation lattices | — |
| [36](#m36) | Nice gluing for four-generator numerical semigroups | — |
| [37](#m37) | Even-cycle decompositions of triangle-free 4-regular graphs | [Open · paused · consolidated paper](problems/37-even-cycle-decompositions/transitions/) · [Through order 30](problems/37-even-cycle-decompositions/separators/) · [Cycle removal](problems/37-even-cycle-decompositions/removal/) · [Small separators](problems/37-even-cycle-decompositions/distant/) · [Interpolation](problems/37-even-cycle-decompositions/routing/) · [Two layers](problems/37-even-cycle-decompositions/splits/) · [Conditional through 90](problems/37-even-cycle-decompositions/flows/) · [Cyclic cuts](problems/37-even-cycle-decompositions/boundary/) · [Girth 16](problems/37-even-cycle-decompositions/neighbourhoods/) |
| [38](#m38) | Rank-one 6×6 matrix recovery with 19 measurements | [Verified prior resolution · yes](problems/38-rank-one-recovery/) |
| [39](#m39) | Birch–Swinnerton-Dyer rank conjecture | — |
| [40](#m40) | Shannon capacity of the seven-cycle | [Paused · strict lower bound](problems/40-shannon-capacity-c7/) |
| [41](#m41) | Length-333 Legendre pairs | — |
| [42](#m42) | Ten Layers — optimal sorting depth on 18 inputs | — |

Other unnumbered targets · [Balan–Wang stability for real phase retrieval](#balan-wang) · [Antiferromagnetic biclique maximization for cubic graphs](#cubic-biclique) · [Irving–Leather power-of-two conjecture](#irving-leather-power-of-two) · [APN family and CCZ-equivalence to permutations](#apn-ccz) · [Ádám’s conjecture for tournaments](#adams-tournaments) · [Off-diagonal books sharing a triangle](#off-diagonal-books) · [TOPP 68 · Rolling-die cycles](#topp-68).

## Prior work

These eight investigations are outside the active queue. The ID links to the original question and the last column to the research record. All eight have partial results.

| ID | Investigation | Research record |
| --- | --- | --- |
| [04](#m04) | Character tables and derived length | [Order at least 65,536](problems/04-character-tables/) |
| [07](#m07) | Golomb’s punctured de Bruijn conjecture | [Orders through ten and structural exclusions](problems/07-punctured-de-bruijn/) |
| [11](#m11) | Smooth nonorientable four-genus of 11n36 | [Locally flat genus one, smooth genus one or two](problems/11-knot-11n36/) |
| [13](#m13) | Exact counting of simple polygonalizations | [Two fixed-parameter algorithms](problems/13-polygonalization-counting/) |
| [17](#m17) | Slope number at maximum degree four | [Example requiring six slopes and restricted upper bounds](problems/17-degree-four-slopes/) |
| [25](#m25) | AME(8,6) on eight six-level systems | [28 perfect cut pairs and necessary conditions](problems/25-ame-8-6/) |
| [26](#m26) | Rational 4×4 matrix multiplication in at most 47 products | [Ten-term exclusions and a twelve-slot core result](problems/26-rational-matrix-multiplication/) |
| [Unnumbered](#star-chromatic-index) | Star chromatic index of subcubic multigraphs | [Six-color reductions and extension bounds](problems/star-chromatic-index/) |

## Problem statements

<a id="m01"></a>

### 01. Minimum base for relation algebra 61_65

**Result folder:** `problems/01-relation-algebra-61-65`.

**Result (29 November 2026).** A [21-point representation](problems/01-relation-algebra-61-65/) gives a representation on fewer than 27 points; Peter Jipsen had found a representation on the group of order 21 earlier (communicated by R. Maddux, December 2026). The exact minimum remains undetermined here. [Paper](problems/01-relation-algebra-61-65/paper.pdf) · [Lean 4 formalization (clean rebuild pending)](problems/01-relation-algebra-61-65/lean/RelationAlgebra6165.lean)

**Question.** Is 27 the smallest possible base size for a representation of the relation algebra $61_{65}$, as asked in Atkins's Question 7.2?

**Scope and resolution.** A representation on fewer than 27 points, verified against the complete relation-algebra multiplication table, gives a negative answer. A positive answer must exclude every representation on every smaller base. Searching only a preferred construction family cannot establish that lower bound. The 27-point construction is the comparison instance identified in the supplied plan.

**Source:** [Atkins, Question 7.2, specified version](https://arxiv.org/html/2605.14190v1#S7).

<a id="m02"></a>

### 02. Binary avoidability of ABCDADC.CDADCBA

**Result (29 November 2026).** The [explicit binary morphic word](problems/02-formula-avoidability/) avoids both fragments under every shared non-erasing substitution. Two finite descent computations establish index 2. [Paper](problems/02-formula-avoidability/paper.pdf) · [Certificate replay](problems/02-formula-avoidability/checker/) · [Lean scope](problems/02-formula-avoidability/lean/)

**Question.** Does the formula `ABCDADC.CDADCBA` have avoidability index 2 or 3?

**Definitions.** The dot separates fragments. An occurrence uses one consistent non-erasing morphism on the variables across both fragments; it is not a separate substitution for each fragment. Avoidance concerns factors of an infinite word.

**Resolution.** Construct an infinite binary word avoiding the formula and prove avoidance, or prove that no such binary word exists. The supplied plan identifies a known ternary upper bound. An arbitrarily long-looking finite prefix alone does not settle infinite avoidance; a finite exhaustive certificate needs a sound argument connecting it to the infinite statement.

**Source:** [Ochem–Rosenfeld, original article](https://doi.org/10.37236/9593).

<a id="m03"></a>

### 03. Five-cut tangram avoidance

**Result folder:** `problems/03-five-cut-tangrams`.

**Result (29 November 2026).** [The exact value is $t(5)=5$](problems/03-five-cut-tangrams/). Length 32 forces a five-cut tangram on four letters. A 256-uniform code gives an infinite five-letter avoiding word. [Paper](problems/03-five-cut-tangrams/paper.pdf) · [Reproduction](problems/03-five-cut-tangrams/verify.sh) · [Lean 4 formalization (full build not yet independently reproduced)](problems/03-five-cut-tangrams/lean/ExactAudit.lean)

**Question.** Determine $t(5)$, the smallest alphabet size admitting an infinite word with no factor that is a tangram of cut number at most five, under Ochem–Pierron's definitions.

**Scope and resolution.** Preserve the source's definitions of tangram, cut and occurrence. The bound carried forward from the supplied plan is $4\le t(5)\le6$. A resolution establishes matching upper and lower bounds for one value. Avoidance of tangrams with exactly five cuts is a weaker target; finite prefixes alone do not prove an infinite construction.

**Source:** [Ochem–Pierron, original paper](https://dmtcs.episciences.org/articles/16023/download).

<a id="m04"></a>

### 04. Character tables and derived length

**Result folder:** `problems/04-character-tables`.

**Question.** Kourovka 20.55 asks whether finite solvable groups of derived lengths exactly 2 and 4 can have identical ordinary complex character tables.

**Scope and resolution.** Equality is up to a valid correspondence of conjugacy-class columns and irreducible-character rows, not merely equal character degrees. A construction must identify the groups, verify their derived lengths, and certify the table correspondence. Otherwise, a universal impossibility proof resolves the question.

**Partial investigation:** [Order ≥ 65536 and the finite conjugation-image exclusion](problems/04-character-tables/prime-power.md). A [character-row obstruction](problems/04-character-tables/graded-obstruction.md) excludes the degree-one-generated graded Lazard family. The [mixed-order theorem](problems/04-character-tables/mixed-large-prime.md) excludes odd kernel primes for a smallest mixed witness and the [binary-kernel restrictions](problems/04-character-tables/mixed-binary.md) give a mixed minimum of at least 335,544,320. The exact question remains unresolved here.

**Source:** [Kourovka Notebook, problem 20.55](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/11/21tkt.pdf#page=165).

<a id="m05"></a>

### 05. The 2n−2 state-avoidance bound

**Result folder:** `problems/05-state-avoidance`.

**Resolution (29 November 2026).** A complete, strongly connected, synchronizing binary automaton on 20,481 states needs at least 43,531 letters to avoid its designated state, exceeding 40,960. Lean 4.19.0 verifies the exact negation. The written proof gives an explicit Ω(n log n) family on infinitely many state counts. [Paper](problems/05-state-avoidance/paper.pdf) · [Verification and transition table](problems/05-state-avoidance/resolution/)

**Further results (14 December 2026).** The [new preprint](problems/05-state-avoidance/minimum/avoidance.pdf) gives a construction at every sufficiently large order with distance asymptotic to (1/4) n log₂ n. A written proof gives a 4,033-state example. A finite check gives one on 2,305 states. For the November table, a computer-assisted exclusion and [210 replays](problems/05-state-avoidance/minimum/) give the exact minimum 45,863. These results are separate from the Lean certificate.

**Question.** In every complete, strongly connected, synchronizing deterministic finite automaton with state set $Q$, $|Q|=n\ge2$, does each state $q$ admit a word $w$ such that $|w|\le2n-2$ and $q\notin\delta(Q,w)$?

**Scope and resolution.** All three automaton hypotheses are binding. A counterexample must verify them and certify that no word within the bound avoids the chosen state. The source-plan correction preserves strong connectivity from the original Conjecture 5; the cited survey's Conjecture 2 must not silently replace that formulation.

**Sources:** [Original Kisielewicz–Kowalski–Szykuła paper](https://jakubkowalski.tech/Publications/Kisielewicz2016ExperimentsWith.pdf); [later survey, Section 2.2](https://arxiv.org/html/2608.24245v2#S2.SS2).

<a id="m06"></a>

### 06. Extremal total H1 persistence

**Result folder:** `problems/06-extremal-persistence`.

**Question.** Do the extremal filtrations specified in Section 7 of Beers–Botnan globally maximize total first-homology persistence among all graph filtrations from the empty graph on $n$ vertices to $K_n$ that add exactly one edge at each step, after taking flag complexes?

**Binding conventions.** Use the source's coefficient field, edge-count indexing and definition of total persistence. The target is SoCG Conjecture 34, corresponding to arXiv Conjecture 2. A result about nearby Conjecture 3 is not a resolution of this target.

**Resolution.** A proof covers all allowed filtrations and all applicable $n$. A counterexample supplies an allowed filtration with rigorously computed persistence exceeding the proposed extremum. Results for a restricted filtration class remain partial.

**Result.** [Counterexample on twelve vertices](problems/06-extremal-persistence/). The filtration through $K_{5,7}$ scores 520 over every field. Every Section 7 representative through $K_{6,6}$ scores 519. [Lean theorem](problems/06-extremal-persistence/homology/Acceptance.lean) · [Reproduction](problems/06-extremal-persistence/homology/). The [revised paper](problems/06-extremal-persistence/paper.pdf) separately proves the bound of 519 for all orders with 25 bars.

**Source:** [Beers–Botnan, SoCG 2025 paper](https://doi.org/10.4230/LIPIcs.SoCG.2025.14).

<a id="m07"></a>

### 07. Golomb’s punctured de Bruijn conjecture

**Result folder:** `problems/07-punctured-de-bruijn`.

**Question.** For $n\ge1$, must every cyclic punctured binary de Bruijn sequence of length $2^n-1$ with ideal nonzero-shift periodic autocorrelation be an m-sequence, under the source's Section 7 conventions?

**Definitions.** Every nonzero binary word of length $n$ occurs exactly once as a cyclic window. Under $0\mapsto+1,\ 1\mapsto-1$, every nonzero-shift periodic autocorrelation equals $-1$. The source’s m-sequence and equivalence conventions apply.

**Resolution.** The alternatives are a proof for every allowed $n$ or a certified sequence meeting both premises that is not an m-sequence. Ideal autocorrelation without the punctured de Bruijn condition is a different problem.

**Partial result.** [Evidence and reproducible checks](problems/07-punctured-de-bruijn/) cover orders one through ten. An order-eleven counterexample requires linear complexity at least 77. The general implication remains unresolved. The [resumed investigation](problems/07-punctured-de-bruijn/#structural-results-from-the-resumed-investigation) gives a lower bound on feedback changes and a parity criterion tested on hyperoval sequences. The [final window-first experiment](problems/07-punctured-de-bruijn/final/) identifies exact failed lags at orders eleven and fifteen.

**Source:** [Original cited article, Section 7](https://doi.org/10.1007/s10623-026-01841-x).

<a id="m08"></a>

### 08. Order of the universal involution group G4

**Result folder:** `problems/08-universal-involution-group`.

**Question.** Determine the order of the universal group $G_4$ generated by four involutions and satisfying $(xy)^4=1$ for every pair of involutions $x,y$ in the group, as specified in Kourovka 20.50.

**Scope and resolution.** Finiteness is not assumed: an exact finite order or a proof of infinitude resolves the target. The relation applies to all involutions, not just the four listed generators. A representation, finite quotient or presentation imposing only generator-pair relations does not by itself determine the universal group. Computational certificates must justify the universal upper and lower bounds they claim.

**Result (3 December 2026).** The computer-assisted preprint proves that the universal group is a finite $2$-group of order $2^{268}$ and class ten. A certificate places a rank-three center word in the hypercenter of the four-generator group. The resulting parity decomposition into four commuting subgroups proves ordinary finiteness. A separate marked upper computation and verification of every involution-pair family give the exact order. [Manuscript](problems/08-universal-involution-group/paper.pdf) · [Verification scope and source](problems/08-universal-involution-group/verification.md) · [Earlier reductions](problems/08-universal-involution-group/exploration-index.md)

**Source:** [Kourovka Notebook, problem 20.50](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=165).

<a id="m09"></a>

### 09. Complexity of 3×n map folding

**Resolved in a research preprint, 14 December 2026.** Unrestricted recognition in the [static model](https://erikdemaine.org/theses/tmorgan.pdf#page=10) is NP-complete. A polynomial-time algorithm exists if and only if P = NP. The [proof](problems/09-map-folding/grid-hardness.pdf) reduces 3SAT to an explicitly labeled grid of quadratic width. Its two seams transmit one permutation and its reverse. The reduction eliminates every auxiliary comparison from the input. Hardness persists with both seam strings fixed by the variable count. More generally, at each input length every NP language admits a [projection](problems/09-map-folding/lean/PinFamily.lean) with both seams fixed and each bit represented by three labels and their three complements. Six changes are optimal among locally admissible maps with fixed seam labels and mountain counts per row. In another construction the input comes with compatible two-row folds, a fold after reversing three labels along one cut and folds of two submaps agreeing on all but sixty columns. A separate construction places both crossing pairs at the two bottom corners. Recognizing minimal nonfoldability under restriction to proper rectangles is DP-complete. [Source](problems/09-map-folding/grid-hardness.tex) · [arXiv package](problems/09-map-folding/grid-hardness-arxiv.tar.gz) · [Scope and independent checks](problems/09-map-folding/verification.md) · [Machine proof in Lean 4](problems/09-map-folding/lean/MachineCompleteness.lean)

The [20 December revision](problems/09-map-folding/#corrections-of-20-december-2026) specifies a common pair of matching pages in Lemma 4.4 and includes the [Lean statement on physical inputs](problems/09-map-folding/lean/PhysicalClassification.lean) in the source package. The counting proof makes the zero-weight checks explicit.

**Earlier results.** The [11 December preprint](problems/09-map-folding/changing-page.pdf) gives exact recognition, construction and counting in time polynomial in the width, number of ideals and largest second-place load across the four pages. The load counts pending hinge orders consistent with endpoint precedence. Even when eight chains cover the hinge order, both seams can require exponentially many distinct orders simultaneously for exact continuation. [Algorithm, lower bounds and checks](problems/09-map-folding/changing-page.md)

A fold with at most $r$ middle runs after $k$ omissions can be recognized in $n2^{O(r+k+t)}$ time; splittable middle hinges give a separate MV-only bound. [Run search and subsequence obstruction](problems/09-map-folding/middle-runs.md) Recognition takes $n2^{O(h+t)}$ time for $h$ omissions from a physically monotone forced middle chain and $t$ equal-sign triple centers across the two seams. [Algorithm and proof](problems/09-map-folding/damaged-spine.md) Recognition takes linear time for an increasing middle row when both directed seam sign strings have runs of length at most two. [Proof and recognizer](problems/09-map-folding/short-seam-runs.md) Six-column blocks encode set disjointness across the two strips even with a forced monotone middle row. [Construction and Lean-checked block](problems/09-map-folding/row-disjointness.md) The MV-only recognizer runs in polynomial time in the width and the two strip topological-order counts, using an outerplanar graph of gap constraints. [Proof, implementation and verification scope](problems/09-map-folding/gap-runs.md) Lean verifies a half-integral signed LP solution, compatible folds of both strips and the absence of a full stack on the same thirteen-column input. The signed-crossing test fails even on the convex hull of genuine topological orders. [Balanced pair and triple](problems/09-map-folding/balanced-cancellation.md) Comparison hulls of actual folds have worst-case extension complexity $2^{\Theta(n)}$, and optimizing weighted layer preferences over genuine folds is NP-hard on a fixed family. [Linear-width construction](problems/09-map-folding/fold-correlation.md) Optimizing a weighted signed crossing score over hinge-respecting orders is NP-hard even on a fixed family of foldable grids. [Auxiliary optimization bound](problems/09-map-folding/signed-pricing.md) [Counterexamples and proofs](problems/09-map-folding/signed-lp.md) A signed LP solution coming from a total preorder always rounds to a fold. [Rounding and bounded-group search](problems/09-map-folding/weak-order.md) For columns with their middle cell between the outer cells, every locally valid completion folds precisely for profiles with consecutive orientation changes. [Classification and obstruction](problems/09-map-folding/orientation-profiles.md) A linear-time reduction gives width at most $13k+29$ for $k$ columns outside a longest interval with fixed per-row longitudinal directions, and $4k+3$ in the forced-order case. [FPT algorithm and witness lift](problems/09-map-folding/monotone-kernel.md) An isolated-pin family of exponential size at each width admits a linear-time recognition and witness algorithm. Opposite terminal choices yield acyclic minimal obstructions with one exceptional label on each seam at every odd width of at least five. [Classification and proof](problems/09-map-folding/pin-language.md) Constant and strictly alternating labels are exactly the horizontal seam patterns that guarantee row deletion for every locally valid completion. Unique strip topological orders admit quadratic recognition. At width $2m+4$ at least $\binom{m}{\lfloor m/2\rfloor}$ nonfoldable grids have every proper contiguous column submap foldable. Some foldable grids force linearly many switches between their left and right halves in every layer order, even at the exact midpoint. A nine-column strip pair requires an interior cut after arc-consistency pruning. Decoding three longitudinal paths gives $O^*(45.845^n)$ recognition time with linear working bits. One five-column assignment admits no genuine stamp trace along any Hamiltonian path. A disjointness reduction proves a matching one-pass space lower bound, including for bounded-error algorithms. Quadratic length in the number of marked middle-row cells is necessary and sufficient to realize all their orders. Fully labeled grids realize arbitrarily many independent clause tests. They also copy an unbounded vector of seven-state choices across a midpoint and, for even vector length, across arbitrarily many adjacent passes. [Proof and LRAT checks](problems/09-map-folding/mirror-register.md) Selecting crease labels independently in two-frame blocks can also reset marked bits while preserving all other comparisons. [Programmable reset theorem](problems/09-map-folding/programmable-resets.md) A 26-column map imposes a joint constraint on adjacent triples while retaining both full seven-state marginals. [Exact adjacent relations](problems/09-map-folding/paired-clause.md) Across 16 tested two-arm replacements the opposite arm admits either all 49 input pairs or none; none of the 10 foldable cases transports a nonconstant function of those inputs into the right six-bit readout. Another 144 symmetric short-cap choices fail to transport both parity tests with their full domain. At even widths every fold is isolated under adjacent rank swaps; an exact union of partial-order extension families can require at least $2^{n/4}$ terms. [Representation lower bound](problems/09-map-folding/poset-cover.md) Exact readout grammars of fixed fan-out and rule rank also require exponential size on a multiple-pass family. [Grammar bound](problems/09-map-folding/readout-grammars.md) An earlier NP-completeness result supplied one extra permutation matching column comparisons across the midpoint on a fixed MV pattern for each constructed width. The new proof implements strip inequalities directly with crease labels. Lean verifies counterexamples to the common-middle-order strip test and its strengthening by pairwise order propagation. [Argument, code and formal verification](problems/09-map-folding/)

**Question.** Can unrestricted flat foldability of a $3\times n$ square-grid crease pattern with prescribed mountain–valley labels be recognized in polynomial time?

**Scope and resolution.** Use the cited source's input and geometric folding model. Recognition of a sequence of simple folds is not the same question. A positive result needs a correct algorithm and polynomial complexity in the encoded input. A negative complexity classification must actually exclude such an algorithm under stated assumptions; improved exponential algorithms or restricted crease patterns remain partial.

**Source:** [Cited Edmonds/map-folding problem record](https://ics.uci.edu/~eppstein/pubs/ACM-UCI-2026.pdf).

<a id="m10"></a>

### 10. A new binary aperiodic Golay length

**Result folder:** `problems/10-golay-pairs`.

**Question.** Does any binary aperiodic Golay complementary pair have positive length outside

```math
\{2^a10^b26^c:a,b,c\in\mathbb Z_{\ge0}\}?
```


**Definitions and resolution.** A pair $u,v\in\{-1,+1\}^N$ is complementary when the sum of their aperiodic autocorrelations is zero at every nonzero lag. An exact pair at a length outside the displayed family resolves existence positively; a universal exclusion resolves it negatively. Periodic or nonbinary pairs are different objects. Exhaustive exclusion of finitely many lengths is partial.

**Investigation paused.** The [finite descent paper](problems/10-golay-pairs/descent/descent.pdf) classifies the case of at most three normalized rotation parameters outside $0,\pm1$. For exactly $e\le3$ exceptions the lengths are precisely $2^j10^e$ for $j\ge0$. For any positive $e$, a pair longer than $2^{10e-4}$ yields two smaller Golay lengths. Shortening the gaps between mixed radix digits gives a finite existence test for any fixed odd part and fixed count of nondyadic parameters. That count has no general upper bound in this argument. [Sources, verification and credit](problems/10-golay-pairs/descent/) · [Status and remaining obstruction](problems/10-golay-pairs/status-2026-12-20.md)

**Finite result.** No binary aperiodic Golay pair exists at length 106, 116, 122, 130, 136, 146, 148, 164, 212 or 244. All lengths through 169 are classified. [Earlier proof](problems/10-golay-pairs/paper.pdf) · [Reproducible searches](problems/10-golay-pairs/). Lean checked all 18,854 archived length-136 sign exclusions in both orders. [Formal scope](problems/10-golay-pairs/lean/length136-verification.md). At every odd prime divisor of a smallest outside-family length, both reduced and compressed filter degrees are at least ten, and both filters have at least five nonzero terms. The [quaternary rank bound](problems/10-golay-pairs/quaternary-rank.md) strengthens the minimum to six away from five. The [six-term classification](problems/10-golay-pairs/six-tap-primes.md) raises it to seven outside the primes 5, 13 and 17, including at 41. [Companion proof](problems/10-golay-pairs/filter-descent.pdf) · [Exact filter search](problems/10-golay-pairs/global_filters.md). The complete length-146 computation covered 34,092,088,321 fold classes and rejected 144 ordered sign cases. Lean checked each archived sign case in both orders. [Length-146 kernel receipt](problems/10-golay-pairs/certificates/146-kernel-receipt.json) · [Length-146 receipt](problems/10-golay-pairs/certificates/146-run.json). The next unsettled candidate is 170. The general length question remains open. Products from [seven listed ternary seeds](problems/10-golay-pairs/weight13-product.md) descend by 26. Lean verifies the [field-thirteen ternary recurrence](problems/10-golay-pairs/ternary-trinomials.md). The [signed affine symmetry theorem](problems/10-golay-pairs/odd-affine-symmetry.md) applies at every odd half-length greater than one. At 164, each agreement mask has both values in every residue class modulo four and admits no nonzero signed cyclic shift. [Residue classes](problems/10-golay-pairs/length164/residue_four.md) · [Translation proof](problems/10-golay-pairs/length164/half_reflection.md). The [length-164 preprint](problems/10-golay-pairs/length164/descent.pdf) proves half-length descent when both agreement masks repeat or complement their halves at length $4m$ with $m$ odd. The [complete exclusion at 164](problems/10-golay-pairs/length164/golay164.pdf) completes the two remaining balanced multiplicity patterns in both factor orders. It rechecks the 18 higher cases. [Lean 4](problems/10-golay-pairs/lean/Search164.lean) derives the reduction to an 82-pair or one of 22 nonregular cases. It checks all 2,635 sign exclusions in both orders. The native enumerations remain outside Lean. [Receipts and scope](problems/10-golay-pairs/length164/reproduction.md)

The [paper on lengths 212 and 244](problems/10-golay-pairs/fourprime/fourprime.pdf) excludes both lengths. At each length exactly 512 ordered pairs have all positive-lag sums divisible by 64. None have all of them divisible by 128. Three complete traversals and the sign tests agree. For a pair at length 164 whose lag sums all vanish modulo 32, fifteen fixed lags suffice to detect failure modulo 64. The paper proves that fewer cannot suffice. [Proof records and formal scope](problems/10-golay-pairs/fourprime/) · [Current sources](problems/10-golay-pairs/status-2026-12-14.md)

The [short-gap classification](problems/10-golay-pairs/gaps/gaps.pdf) covers every length when one through five sites are missing within the agreement span. Exactly five missing sites are impossible. With two intervals and odd half-length $m$, any gap $y>1$ must exceed 25 and $m=O(y^3)$. [Certificates and verification scope](problems/10-golay-pairs/gaps/)

The [division theorem](problems/10-golay-pairs/division/division.pdf) characterizes when a polynomial congruence forces shorter pairs. At length 170 the ordinary lag equations modulo 85 alone imply exact cancellation. [Proofs, independent checks and Lean scope](problems/10-golay-pairs/division/)

The [short-solution theorem](problems/10-golay-pairs/short/short.pdf) detects integral factors from a congruence. A solution of energy ten at modulus five forces a binary Golay pair at one tenth the length. [Lean proof and independent checks](problems/10-golay-pairs/short/)

The [skew-row theorem](problems/10-golay-pairs/skew/skew.pdf) proves Craigen and Koukouvinos’s Conjecture 4. A nonzero skew row in a ternary complementary pair forces weight four. [Lean proof](problems/10-golay-pairs/skew/SkewConjecture.lean) · [Independent tests and scope](problems/10-golay-pairs/skew/). At nonsquare weights above two, a symmetric row forces weight five.

The [primitive ternary classification](problems/10-golay-pairs/ternary/ternary.pdf) covers all lengths through weight 19. A short solution at modulus 13 forces descent by 26. At modulus 17 no such solution exists. The packing bound of $17/18$ is sharp. [Records and verification](problems/10-golay-pairs/ternary/)

The [rank-two classification](problems/10-golay-pairs/hermitian/hermitian.pdf) recovers a short solution’s support from the Hermitian form of the congruence. The accompanying constructions give unbounded minimum in fixed rank. [Lean proofs and independent checks](problems/10-golay-pairs/hermitian/)

The [complementary-divisor theorem](problems/10-golay-pairs/energy170/energy170.pdf) gives descent for every first factor of norm 2 through 19. At 170, the disjoint-row congruences at 5 and 17 would require coefficient energies of at least 15 and 51. The native searches are replayable. Lean checks the exchange equations, factor criterion and terminal sign exclusions. [Records, code and verification](problems/10-golay-pairs/energy170/)

The [mean-three classification](problems/10-golay-pairs/spectra/spectra.pdf) restricts a solution at either threshold to one or three positive lags with nonzero autocorrelation sum. Lean checks the alternatives from the binary equations. The same paper gives a uniform gap for cosine sums with at least four frequencies. [Proof files and exact checks](problems/10-golay-pairs/spectra/)

The [rotation theorem](problems/10-golay-pairs/rotations/rotations.pdf) classifies all lengths attainable with exactly two exceptional parameters. At every length $85\cdot2^a$ the [two-pole argument](problems/10-golay-pairs/threepoles/threepoles.pdf) raises the required number of parameters with odd factors in their denominators to **four**. Some denominator contains a prime outside the length. Lean derives the rational product from the binary lag equations and checks the algebraic contradiction at two simple poles under the endpoint hypotheses proved in the paper. [Normalization](problems/10-golay-pairs/rotations/) · [Two-pole verification](problems/10-golay-pairs/threepoles/)

For **every** length $85\cdot2^a$ the [common-gap theorem and integral factor argument](problems/10-golay-pairs/fourpoles/fourpoles.pdf) raise the lower bound to **five**, with no bound on the number of ordinary rotations. [Reproduction and formal scope](problems/10-golay-pairs/fourpoles/)

At 170 the [denominator bound](problems/10-golay-pairs/poles170/poles170.pdf) is **six**. The last two products, each with factors of weights five and seventeen, fail the required counts modulo seventeen. [Reproduction, independent checks and formal scope](problems/10-golay-pairs/poles170/)

The [rank criterion](problems/10-golay-pairs/modthree/modthree.pdf) recovers two shorter binary pairs from a matrix of rank at most three over an odd field. At 170, at least eleven rotation parameters must remain nonzero modulo three. Through nine active parameters, the possible lengths are exactly $2^a10^b26^c$ with $a+4b+9c\le9$. [Two enumerations, lag checks and formal scope](problems/10-golay-pairs/modthree/)

The [prefix Gram criterion](problems/10-golay-pairs/prefix/prefix.pdf) gives descent by 10, 20, 26 or 40 from a primitive reciprocal filter of effective degree at most 16. At 170, each orientation requires both effective degrees to reach 17 and at least one ordinary degree to reach 19. Two searches agree on [all 87 groups](problems/10-golay-pairs/prefix/records/pade.txt). The Smith factors determine whether the primitive filter lifts through any given power of the prime. [Reproduction and Lean scope](problems/10-golay-pairs/prefix/)

[Cyclic and negacyclic reductions](problems/10-golay-pairs/periods/periods.pdf) at length 170 exclude mass one for every period at least 151, at both 5 and 17. Any mass-three vector at either modulus would have no nonzero combined autocorrelation beyond lag 150. [Two searches in each range and all terminal tests](problems/10-golay-pairs/periods/)

The [standard period theorem](problems/10-golay-pairs/smallperiods/smallperiods.pdf) gives reduced minimum one through period five for every disjoint-row congruence. It classifies all sets of standard cyclic periods for rank-two Laurent forms, and all sets for the negative sign. These examples test the limits of lattice arguments. [Proof scope and finite checks](problems/10-golay-pairs/smallperiods/)

For integral complementary pairs of norms 13 and 17, every common nonzero root of a row and its reciprocal [lies on the unit circle](problems/10-golay-pairs/triple/triple.pdf). At length 170 a direction of spacing at least five modulo five forces at least four classes in the shifted ternary split. [Proof, records and formal scope](problems/10-golay-pairs/triple/)

At length 170, the [antipodal product test](problems/10-golay-pairs/affine170/affine170.pdf) excludes every extra affine symmetry of the disagreement with reversal. At all odd half-lengths greater than one, this disagreement has no proper period through 25. [Replay and Lean reductions](problems/10-golay-pairs/affine170/)

A [classification of products](problems/10-golay-pairs/chains/chains.pdf) of primitive ternary factors of weight at most 19 forces every side of a binary Golay array to have classical length. Dividing such a product once by two cannot give length 170. [Replay and Lean lemmas](problems/10-golay-pairs/chains/)

At length 170, the [spacing theorem](problems/10-golay-pairs/spacing/spacing.pdf) forces spacing one at moduli 85 and 17, and at most four at modulus 5, for the determinant congruence of the disjoint rows. [Records and formal scope](problems/10-golay-pairs/spacing/)

A binary pair has only [dyadic rotation parameters](problems/10-golay-pairs/dyadicfilters/dyadicfilters.pdf) exactly when its normalized list has the prescribed blocks of sizes two and ten. The possible lengths in this class are $2^a10^b$. [Lean proof of the prime restriction](problems/10-golay-pairs/dyadicfilters/DyadicLength.lean)

No [product of integral complementary pairs](problems/10-golay-pairs/normalization/normalization.pdf) of weights at most 19 or equal to 34 gives a binary pair at length 170 after division by a power of two. [Two complete computations and Lean scope](problems/10-golay-pairs/normalization/)

For the two ternary supports obtained by splitting a binary Golay pair twice, [three unmatched sites after a nonzero relative shift](problems/10-golay-pairs/mismatch/mismatch.pdf) force length ten. Zero or two unmatched sites imply descent to half the length. [Tests and Lean scope](problems/10-golay-pairs/mismatch/)

At 170 the split supports must differ at [at least seven sites under every relative shift and reflection](problems/10-golay-pairs/reflection/reflection.pdf), and at least three normalized rotation parameters must have even denominator. [Calculations and formal scope](problems/10-golay-pairs/reflection/)

The [compression theorem](problems/10-golay-pairs/compression/compression.pdf) characterizes increasing compressions that group whole lag equations. The [labeling theorem](problems/10-golay-pairs/compression/rounding.pdf) treats arbitrary order at lengths congruent to four modulo eight and bounds nonaffine labels at odd half-lengths. The [inverse product theorem](problems/10-golay-pairs/dyadic/dyadic.pdf) recovers both factors for a coprime repeated mask at any multiplicity greater than one. It also gives a rank test and a descent for periods $2p$ when $p$ is an odd prime for which $2,-1$ generate the units modulo $p$. At volume twice an odd number, every [binary Golay array](problems/10-golay-pairs/product/product.pdf) has at most one nontrivial side.

For odd $m$ with $2^k\equiv-1\pmod m$ for some $k$, every [binary Golay array pair of volume $4m$](problems/10-golay-pairs/rectangle/rectangle.pdf) with at least two nontrivial sides is a product of two sequence pairs of those side lengths. Both sides are twice odd. This answers Jedwab and Parker's two array questions for these volumes and gives the exact count of pairs with equal runs at length $8m$.

The [single reflected change theorem](problems/10-golay-pairs/swaps/swaps.pdf) proves that moving one agreement site to its reflection permits only lengths 4, 10 and 26 from the first half and only 4 and 10 from the even sites, for half-lengths greater than one. For these two types of agreement set, divisibility of every nonzero lag sum by 64 already forces exact cancellation.

**Source:** [Cited Golay-pair paper](https://arxiv.org/abs/1602.03722).

<a id="m11"></a>

### 11. Smooth nonorientable four-genus of 11n36

**Result folder:** `problems/11-knot-11n36`.

**Question.** Is the smooth nonorientable four-genus of knot $11n36$ equal to 1 or 2?

**Progress.** A band to 19nh_000055346 is certified up to mirror by an exact knot-complement calculation. The smooth genus remains open. [Construction and cap tests](problems/11-knot-11n36/caps/level-search.md).

**Resolution.** Genus one is equivalent to a smooth properly embedded Möbius band in $B^4$ bounded by the specified knot. Excluding such a band establishes genus two. A topological surface without the required smoothness, or a search exhausting only a selected family of band moves, does not establish the requested result.

**Source:** [Cited knot-genus paper](https://arxiv.org/html/2611.04243v1).

<a id="m12"></a>

### 12. LOCC discrimination of three maximally entangled states

**Result folder:** `problems/12-locc-triples`.

**Question.** Is every triple of mutually orthogonal maximally entangled pure states in $\mathbb C^4\otimes\mathbb C^4$ perfectly distinguishable from one copy by unrestricted two-way LOCC, without additional shared entanglement?

**Resolution and convention.** A universal protocol or a rigorous counterexample must address arbitrary triples and exact discrimination. The cited paper describes full operational LOCC but does not specify a finite-round, infinite-round or topological-closure convention. The final theorem must make its round and limiting scope explicit. An impossibility result for a restricted number of rounds cannot silently become impossibility for full LOCC. One-way, generalized-Bell-only, PPT, separable and asymptotic results are not interchangeable with the target.

**Resolution.** Yes. Either party may start. At most three classical messages suffice for the receiver to learn the label. A real two-dimensional compression provides a rank-two split when the one-way construction does not apply. The direct proof includes repeated spectra and singular skew compressions. The Lean theorem begins with arbitrary maximally entangled, orthogonal state amplitudes and proves the identity probability matrix for each choice of sender. Whether two messages always suffice is open. [Paper](problems/12-locc-triples/paper/main.pdf) · [Source archive](problems/12-locc-triples/paper/paper-source.tar.gz) · [Verification](problems/12-locc-triples/verification.md) · [Earlier reductions](problems/12-locc-triples/#earlier-reductions-and-examples)

**Sources:** [Nathanson, journal article](https://doi.org/10.1103/PhysRevA.88.062316); [full text, Sections I–II](https://arxiv.org/html/1310.4220v3).

<a id="m13"></a>

### 13. Exact counting of simple polygonalizations

**Result folder:** `problems/13-polygonalization-counting`.

**Question.** Can the number of simple polygonalizations of a planar point set be computed exactly in polynomial time, as asked in TOPP 16?

**Object.** A polygonalization is a simple polygon using exactly the supplied points as vertices, equivalently a noncrossing Hamilton cycle on that point set.

**Resolution and convention.** A positive result needs an exact polynomial-time counting algorithm; a negative classification needs counting hardness with explicit assumptions and reductions. TOPP does not fully specify coordinate encoding, machine model or collinearity assumptions. The theorem must state these, its counting normalization, and why its scope answers TOPP 16. Approximation, a special-case algorithm or faster exponential counting is partial.

**Research status.** [Partial results and reproducible checks](problems/13-polygonalization-counting/README.md). Exact fixed-parameter counting is established for both the number of interior points and the number off a most populated line. The general complexity classification remains open. [Two-sided triangulation test and remaining summation gap](problems/13-polygonalization-counting/two-sided.md). [Exact signed-subdivision identity](problems/13-polygonalization-counting/euler.md).

**Source:** [TOPP 16](https://topp.openproblem.net/p16).

<a id="m14"></a>

### 14. NP membership of pallet loading

**Result folder:** `problems/14-pallet-loading`.

**Question.** Is the following pallet-loading decision problem in NP? Given positive binary-encoded integers $A,B,a,b,n$, can $n$ identical axis-aligned $a\times b$ rectangles fit in an $A\times B$ rectangle without interior overlap, allowing each rectangle a 90-degree rotation?

**Resolution.** Exhibit certificates and a verifier whose lengths and running time are polynomial in the total input bit length, or establish a contrary classification under explicit complexity assumptions. Because $n$ is encoded in binary, listing all placements can be exponentially long. NP-hardness alone does not answer membership in NP.

**24 December 2026.** [Projected columns and matched intervals](problems/14-pallet-loading/matched-intervals.pdf) treats rounded waste bounds even when every sample has a vacancy. Theorem 1.2 gives polynomial bit-time decisions on specified long strips. Proposition 8.2 tests both directions around the residue circle. Theorem 8.3 and Corollary 8.4 give exact families with no extra width threshold and arbitrarily many groups. [Lean](problems/14-pallet-loading/lean/README.md#matched-intervals) proves the one-sample formula and the 68-tile family. The unresolved step is to control simultaneous placements of several partially converted groups. Their incidence counts alone can be feasible when the corresponding packing is impossible.

**21 December 2026.** [Sample order and exact counts](problems/14-pallet-loading/sample-order.pdf) resolves the last tile on two height ranges under the hypotheses of Theorem 1.1. The first permits every width residue, including ties. The second uses a single exceptional column sample. [Indexed certificates](problems/14-pallet-loading/pass_bounds.py) support verification without listing the frames. [Lean](problems/14-pallet-loading/lean/OrderedColumns.lean) proves the exact count for $9\times(9d+4)$ tiles in Theorem 1.2. The obstruction uses the order of intermediate counts. It still needs an extension to neighboring exceptional columns, and arbitrary waste remains open.

**20 December 2026.** [Band movements and sharp bounds](problems/14-pallet-loading/band-moves.pdf) show that requiring consecutive bands to move together preserves reachability with two prescribed budgets. Theorem 4.2 uses the forced totals at two tight slopes. Theorem 5.2 tests the return capacity of a pass. Under the respective hypotheses these decide counts previously requiring a search, even for exponentially many movements. The [formal proof](problems/14-pallet-loading/lean/ZeroColumns.lean) establishes the separate sharp family of Theorem 1.1 directly from real placements. A column with simultaneous positive and negative contributions can prevent recovery of the two budgets. The unrestricted question remains open. [Source](problems/14-pallet-loading/band-moves-arxiv.tar.gz) · [Verification](problems/14-pallet-loading/verification.md#band-movements)

**20 December 2026.** [Interval selection](problems/14-pallet-loading/intervals.pdf) gives a polynomial-bit decision and an indexed optimum for the family in Theorem 1.1. Its exchange count can be exponential. The lower bound on waste in Theorem 2.1 holds at any width under its height and residue hypotheses. Theorem 2.2 leaves at most one tile on the corresponding long boards. Theorem 8.1 settles some of those last counts by a congruence on the vertical bands. [Lean](problems/14-pallet-loading/lean/README.md#interval-selection) proves the flow lemmas and independently checks the exact optimum with two exchanges on a $164\times115$ pallet and its extensions. General NP membership remains open. [Source](problems/14-pallet-loading/intervals-arxiv.tar.gz) · [Verification](problems/14-pallet-loading/verification.md#interval-selection)

**20 December 2026.** [Sampled phase words](problems/14-pallet-loading/wall-words.pdf) give an effective decision after dividing by the tile gcd and compacting the board. For tile sides $a<b$ and compacted walls $W,H$, put $r=W\bmod b$, $t=H\bmod b$. The hypothesis is $WH-nab\le\min(rt,(b-r)(b-t))+b$. The [algorithm](problems/14-pallet-loading/effective.py) takes $2^{2^{\mathrm{poly}(a)}}L^{O(1)}$ bit operations. It also computes the optimum with no waste restriction when $a\le6$. The bound may be very large. [Lean](problems/14-pallet-loading/lean/WallWords.lean) covers the reduction of words and uniqueness of boundary indices. A [separate theorem](problems/14-pallet-loading/lean/TwoTurns.lean) verifies a seven-grid example for all parameters directly against real placements. [Source archive](problems/14-pallet-loading/wall-words-arxiv.tar.gz) · [Verification](problems/14-pallet-loading/verification.md#sampled-phase-words)

**20 December 2026.** [Circle covers and width reductions](problems/14-pallet-loading/turns.pdf) give a uniform algorithm for shorter compacted height $H=\alpha a+\beta b$, with reduced sides $a<b$ and $0\le\alpha<b$, if $\beta=0$, $\alpha a<(\beta+2)b$ or $2\beta\ge a-2$. This includes every $H\ge\lfloor3(a-1)/2\rfloor b$. The running time is $2^{2^{\mathrm{poly}(a)}}L^{O(1)}$ for binary length $L$. On the arithmetic domains, a linear-bit certificate gives [direct access to the grids](problems/14-pallet-loading/arc_schedule.py) of a packing at the predicted upper count or one below. A separate search can decide the remaining count. [Lean](problems/14-pallet-loading/lean/ArcExample.lean) proves that the $1,175\times148$ pallet admits 332 tiles of size $18\times29$ and excludes 333, as part of an infinite family. [Source archive](problems/14-pallet-loading/turns-arxiv.tar.gz) · [Verification](problems/14-pallet-loading/verification.md#circle-covers)

**20 December 2026.** The unrestricted question [remains open in the sources checked](problems/14-pallet-loading/prior-work.md). The [algorithm below four long sides](problems/14-pallet-loading/four-heights.pdf) gives an exact decision for $H<4b,\ W\ge80(a+1)ab$. Its [two-band verifier](problems/14-pallet-loading/two_band.py) checks the entire construction by arithmetic. A second test couples both orientation counts. [Lean](problems/14-pallet-loading/lean/TwoBandExample.lean) proves that $(105+84j)\times45$ admits exactly $55+45j$ tiles of size $7\times12$ at optimum, for every $j\ge0$. [Source bundle](problems/14-pallet-loading/four-heights-arxiv.tar.gz) · [Checks](problems/14-pallet-loading/verification.md#below-four-long-sides)

**19 December 2026.** The [sharp height threshold](problems/14-pallet-loading/long-strips.pdf) gives an exact decision for normalized coprime $4\le a<b$, $H\ge(3a-4)b+4$ and $W\ge30a^2b$. Both wall lengths and both tile sides can grow exponentially in the bit length. A second condition uses the same height on both axes and an area of at least $400a(ab)^2$. The [verifier](problems/14-pallet-loading/coordinated.py) checks a linear-bit description without generating the packing. [Lean](problems/14-pallet-loading/lean/README.md#long-strips) verifies both sharpness families and the long-strip decision from height $ab+2(a-1)(b-1)$. [Scope and replay](problems/14-pallet-loading/verification.md#sharp-height-threshold)

The [variable long side paper](problems/14-pallet-loading/bar-equality.pdf) gives two uniform algorithms with bit cost $2^{\mathrm{poly}(a)}L^{O(1)}$ for normalized tile sides $a<b$ and input length $L$. One tests equality with the longer side's lower bound on waste before rounding. The other finds the optimum when the shorter compacted wall is at distance at least $a^3$ from every multiple of $b$. [Lean](problems/14-pallet-loading/lean/README.md#variable-long-side) proves the change in both dimensions and two infinite families of exact optima. [Verification and limits](problems/14-pallet-loading/verification.md#variable-long-side)

[A finite basis for pallet loading with one tile side fixed](problems/14-pallet-loading/fixed-side.pdf) proves that each fixed normalized shorter tile side $a$ gives a polynomial-time problem. One grid bound works for all other dimensions and counts, as [verified in Lean](problems/14-pallet-loading/lean/FixedSide.lean). A separate [template reduction](problems/14-pallet-loading/grid_kernel.py) gives an explicit search and verification procedure for layouts of at most $k$ grids. The fixed-side proof supplies no computable bound on $k$ as $a$ varies. [Sources and replay](problems/14-pallet-loading/verification.md#changing-the-long-tile-side)

For normalized $3\times b$ tiles the [exact algorithm](problems/14-pallet-loading/short-three.pdf) constructs an optimum in polynomial bit time for all pallets. Both walls at least $5b$ suffice for equality with the bar bound. [Squares of side $5b-3$](problems/14-pallet-loading/lean/ThreeSquares.lean) show the factor is best possible. Lean proves [the large-board equivalence](problems/14-pallet-loading/lean/FrameLarge.lean) and checks the packing obstructions. [An additional test](problems/14-pallet-loading/samples.py) uses intersections of sampled rows and columns for any two distinct tile sides. [Replay and scope](problems/14-pallet-loading/verification.md#short-side-three)

The [uniform bounds paper](problems/14-pallet-loading/pallet.pdf) proves an order-sharp uniform range for attaining Barnes’s bound. At logarithmic area scale, under a side condition, it decides every count below the area floor. The last tile can fail. Sections 22–26 give [polynomial-time bounds and packings](problems/14-pallet-loading/four.py) with direct access even to exponentially many layers. For a shorter normalized wall below four long tile sides the bounds differ by at most one. In that range they coincide unless every filling of the compacted short wall needs exactly two long sides and its length is at least three long sides. Other results include polynomial grid bounds under two size promises, a width reduction, the short-side-two formula, a last-width criterion and an interval of two counts near the short-side grid bound. [Lean and replay scope](problems/14-pallet-loading/verification.md) includes changes of axis lengths, both waste promises of the original-input cyclic criterion and the full short-side grid test.

**Partial result (29 November 2026).** The [entry 14 report and verified artifacts](problems/14-pallet-loading/) give a polynomial-time algorithm when the short pallet side is less than the sum of the tile sides, an exact algorithm parameterized by normalized height, and a counterexample to independent slice counts. General binary NP membership remains open.

The continued investigation proves an [exponential lower bound for flat block and waste lists](problems/14-pallet-loading/separated-vacancies.md), gives short recursive witnesses on that family, and establishes a [conditional barrier to reductions with polynomial tile counts](problems/14-pallet-loading/normalization.md). The unrestricted classification remains open.

A subsequent [width-period theorem](problems/14-pallet-loading/phase-peeling.md) gives NP certificates for polynomial normalized short side, independently of the long side. The [fractional gap](problems/14-pallet-loading/fractional-gap.md) and [succinct verification results](problems/14-pallet-loading/succinct-verification.md) test alternative approaches to the unrestricted question. A [boundary-word theorem and verified surface](problems/14-pallet-loading/tile-group.md) distinguish the exact positive equation from its group and stable relaxations.

**Source:** [TOPP 55](https://topp.openproblem.net/p55).

<a id="m15"></a>

### 15. Two generators preserving group exponent

**Result folder:** `problems/15-two-generator-exponent`.

**Question.** Does every finite group $G$ contain a subgroup generated by at most two elements with exponent equal to $\exp(G)$, as asked in Kourovka 20.49?

**Scope and resolution.** The target includes all finite groups, not only solvable groups. Exponent is the least common multiple of element orders, not group order. A counterexample must establish that every subgroup generated by at most two elements has smaller exponent; otherwise a universal proof resolves the question.

**Resolution.** No. A finite group of exponent 240 has maximum two-generator subgroup exponent 120. This maximum is attained. An inclusion-minimal subgroup of exponent 240 needs exactly three generators and all its proper subgroups have smaller exponent. The [paper](problems/15-two-generator-exponent/paper.pdf) gives the construction and the [Lean proof](problems/15-two-generator-exponent/lean/Acceptance.lean) proves both claims for the usual group exponent. [Source package](problems/15-two-generator-exponent/paper-source.tar.gz) · [Verification](problems/15-two-generator-exponent/lean/README.md) · [Earlier lower bound on counterexample order](problems/15-two-generator-exponent/first-order-exclusion.md)

**Source** · [Kourovka Notebook, problem 20.49, page 168](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt-2.pdf#page=168).

<a id="m16"></a>

### 16. Hamiltonian tetrahedralizations

**Result folder:** `problems/16-hamiltonian-tetrahedralization`.

**Question.** Does every convex three-dimensional polytope admit a tetrahedralization using only its vertices whose face-adjacency dual graph has a Hamiltonian path?

**Definitions and resolution.** There are no Steiner points. Dual vertices represent tetrahedra; two are adjacent when they share a triangular face. The target is a path, not necessarily a cycle. A positive proof must provide or establish existence of an appropriate tetrahedralization for every polytope. A negative example must exclude every allowed tetrahedralization of its polytope, not merely exhibit one unsuitable triangulation.

**Parallel passages.** For a triangular section, a turn in the host mesh specifies two faces and a target in the triangulated child determines an extremal flow. The [construction](problems/16-hamiltonian-tetrahedralization/parallel-passages.pdf) realizes the required parallel visits under a forest condition with a possible degree-four exception, true spokes and projection hypotheses. The [checks](problems/16-hamiltonian-tetrahedralization/slits/) include an exact 26-vertex insertion with a quadrilateral facet. Lean proves that the local traversals splice when the two hulls meet in the old tetrahedron and satisfy the exposed-face and endpoint conditions. The unresolved steps include removing the cycle restriction away from the tight paths and handling all exact degeneracies.

**Triangle transversals.** If deleting at most two true edges removes every three-cycle, including nonfacial ones, a common apex suffices. In the triangle-free case one can avoid a given vertex as apex, and the same apex gives either a Hamiltonian cycle or a path with two prescribed rim contacts. The [proof](problems/16-hamiltonian-tetrahedralization/triangle-transversals.pdf) includes a gluing theorem for triangular sections even when a side is flat. Each half of any cut with at least one true side in a smallest counterexample must have at least two three-cycles containing at least two vertices strictly on that side, and at least four if all cut sides are true. [Exact tests](problems/16-hamiltonian-tetrahedralization/triangle-edges/) include the seven-cell repair of the original seam obstruction. The [Lean proofs](problems/16-hamiltonian-tetrahedralization/lean/README.md#triangle-transversals) verify the graph switches and real-coordinate coning from a supported triangle path. A general proof must also handle cores with many triangles and no such reductions.

**Two prescribed turns.** The [face theorem](problems/16-hamiltonian-tetrahedralization/two-turns.pdf) gives simultaneous omissions on or incident to a face of a cubic bipartite polyhedral graph. When all degrees in a triangulated hexagon are even and two nonconsecutive sides are unused, its chords determine whether a prescribed pair of paths is possible. All three turns remain possible at every node of the surrounding ring. Thus an internal visit at the corresponding triangular section can be replaced with both contacts fixed. This applies to starting meshes on simple and two-plane polytopes when the section is available. [Graph and exact mesh checks](problems/16-hamiltonian-tetrahedralization/turns/) include six examples with quadrilateral facets. The unrestricted case still requires a construction for cores lacking these conditions or a certificate excluding every mesh of a single hull.

**Lifting heights and vertex transversals.** The [new bounds](problems/16-hamiltonian-tetrahedralization/affine-lifts.pdf) rule out a fixed number of affine functions in a minimum defining lifting heights, even if the nontrivial lower subdivision may be refined arbitrarily. One family needs linearly many functions. Another needs at least order $\sqrt n$ vertices to meet all tetrahedra of any Hamiltonian mesh. The [818-vertex certificate](problems/16-hamiltonian-tetrahedralization/lifts/) excludes five such vertices and exhibits a cycle on 1,584 cells. These examples show why a small set of common apices cannot handle the unrestricted problem. The open task is to find compatible paths through the general core without these restrictions, or to rule out every mesh of a fixed hull.

**Opposite edges of hexagons.** The [paired-contact construction](problems/16-hamiltonian-tetrahedralization/opposite.pdf) lifts cycles from a smaller dual when at least one edge in each prescribed pair is used. Deciding that condition is NP-complete even with an ordinary Hamiltonian cycle supplied. The geometric reduction works with free ends, predetermined triangular interfaces and prescribed contact pairs. A [222-vertex example](problems/16-hamiltonian-tetrahedralization/pairs/prism.json) has a 437-cell ordinary path and no path obeying every pairing with the decomposition fixed. A proof of unrestricted existence must allow further changes to the traversal or to the mesh in such instances.

**Gluing along a two-factor.** The [two-layer construction](problems/16-hamiltonian-tetrahedralization/collars.pdf) uses a prescribed even two-factor on the boundary dual of an inner hull. Two marked sides of a disk may have to use different fillings for different pairs. The [four integer examples](problems/16-hamiltonian-tetrahedralization/collars/) include 55 quadrilateral facets in one hull. In a separate family, keeping a cone on any hull containing all sites of the old fragments precludes a Hamiltonian path, even though changing the inner filling gives a Hamiltonian cycle. The remaining task is to find usable pieces in an arbitrary given hull or exclude every possible mesh of an explicit hull.

**Reconstruction.** On a fixed five-connected boundary triangulation, specify exactly the tetrahedra with no boundary triangle. A nonempty prescription has at most one completion. The [proof](problems/16-hamiltonian-tetrahedralization/reconstruction.pdf) gives an integer reconstruction on the sphere and a four-connected version with additional choices. The [programs](problems/16-hamiltonian-tetrahedralization/interior/) recover the full 3,270-cell cycle mesh from 154 specified cells and the boundary. A family requires linearly many such cells for a single spanning path. The choice of interior cells and facet diagonals remains unrestricted in the original question.

**Subdivisions and marked sections.** The [two-cycle and subdivision theorems](problems/16-hamiltonian-tetrahedralization/ladder-passages.pdf) separate the ends of any edge of a cubic bipartite polyhedral graph by a spanning 2-factor with exactly two cycles. At every triangular facet one can prescribe two sides for splicing after simultaneous edge subdivisions, with at most one selected edge per starting triangle. The proof covers these bipartite starting duals and [207 non-Hamiltonian starting duals](problems/16-hamiltonian-tetrahedralization/ladders/). An alternative criterion uses at most `2n−2` edges on every nonempty set of `n` vertices. This gives the marked conclusion at triangular facets of polytopes with at most four odd-sided facets. The unrestricted problem still needs a means of finding such regions or handling more general configurations.

**Even interior degrees.** The [hexagon and heptagon results](problems/16-hamiltonian-tetrahedralization/hexagonal-cycles.pdf) allow arbitrary depth if all interior degrees are even. The construction uses boundary contacts and, where necessary, a different pulling vertex or a triangular section. It covers a simplicial polytope with a vertex of degree at most seven whose nonneighbors all have even degree. The [examples and checks](problems/16-hamiltonian-tetrahedralization/hexagon/) include chordless seven-sided disks where no spanning path exists despite a color imbalance of only one. The parity condition still excludes general cores. The [official entry](https://topp.openproblem.net/p29) lists the unrestricted question as open and credits the earlier maximum-degree-four theorem.

**Small boundary disks.** The [marked disk and gluing theorems](problems/16-hamiltonian-tetrahedralization/rim-paths.pdf) allow arbitrary triangulations up to distance two from a rim of length at most five when degrees at distance two are even. At a triangular section both end faces can be prescribed. The [finite induction](problems/16-hamiltonian-tetrahedralization/dominated/) permits an unbounded number of internal cycles. Greater distances and adjacent odd-degree vertices still require new arguments. The sharp obstructions refer to specified pulls. They leave the unrestricted vertex-only question open.

**Triangulated inner polygons.** The [dissection theorem](problems/16-hamiltonian-tetrahedralization/inner-polygon.pdf) joins cycles by changing the pairing of four contacts on selected strips. The inner triangles may have any tree of side adjacencies. The [recurrence](problems/16-hamiltonian-tetrahedralization/polygon/) is checked for all polygon sizes. Remaining cases include one outer neighbor at a reflex corner without an available change of pairing, and triangulated disks with additional vertices inside the red boundary.

**Pendant cycles in the inner graph.** The [pendant-cycle theorem](problems/16-hamiltonian-tetrahedralization/pendant-cycles.pdf) proves existence when the graph induced by the vertices sharing no facet with an apex is a forest with simple cycles attached at single sites. It supplies a marked gluing operation and allows arbitrary face sizes. [Nine exact examples](problems/16-hamiltonian-tetrahedralization/pendant/) include three different placements of the apex of a host cell. The proof leaves inner faces sharing edges and cycles connected to the rest at several corners.

**Vertex insertion.** [Insertion at any degree](problems/16-hamiltonian-tetrahedralization/fan-insertion.pdf) works when the smaller hull admits a mesh with at most one interior edge. With several cycles in the old dual, the triangles away from the rim need no longer form a single strip or two parallel strips. The same paper gives a sharp linear repair cost for degree four over path duals and counts all fillings with at most one exterior change in a 4-connected family. [Exact checks](problems/16-hamiltonian-tetrahedralization/insertion/) verify paths on the full examples. A remaining question is whether some Hamiltonian starting mesh always permits insertion by a visibility ideal at a suitable low-degree vertex.

**Restoring a missed cell.** The [three-star insertion theorem](problems/16-hamiltonian-tetrahedralization/punctured-traversals.pdf) treats a ten-cell cone on three degree-five vertices with true spokes, a six-vertex rim and three strictly convex projected tips. One or two visits always lift. Three visits fail exactly in a cyclic alignment. Even allowing a change of pairing, the exterior matching 05/12/34 then prevents closing a cycle. [Exact data](problems/16-hamiltonian-tetrahedralization/punctures/) include a general-position failure with one reflex tip. Both thirteen-vertex failures disappear after a single exterior flip. A Tutte path gives a gluing theorem when possible omissions have disjoint repairs. There is no proof that arbitrary cores meet these conditions.

**Disks with two interior vertices.** The [sharp boundary theorem](problems/16-hamiltonian-tetrahedralization/neighboring-stars.pdf) concerns a cone over a triangulated disk with true edges at its two interior vertices. Some triangulation on the rim alone represents every one of its own spanning path systems with the required contacts through five rim vertices and through six in general position. For every rim length from six on, a single coplanar quadruple can rule out every such representation. The [rational examples](problems/16-hamiltonian-tetrahedralization/neighbors/) have Hamiltonian paths on the whole hull. Section 6 also gives a simultaneous insertion theorem for strings of omitted cells, conditional on true spokes and projected crossings.

**Five-connected examples and a pentagonal splice.** The [paper](problems/16-hamiltonian-tetrahedralization/five-connected.pdf) constructs five-connected simplicial types of maximum degree at most sixteen. Every pulling dual needs linearly many disjoint paths. In every realization disjoint strict flips at one pull produce a Hamiltonian cycle. The [1,601-vertex certificate](problems/16-hamiltonian-tetrahedralization/pentagons/) uses 77 flips and checks 3,270 tetrahedra in cyclic order. A disk of 41 triangular facets has all twenty nonempty noncrossing transition patterns after at most one flip. The gluing theorem permits polygonal facets elsewhere.

**Which contacts can be prescribed at an edge star?** The [classification](problems/16-hamiltonian-tetrahedralization/star-routing.pdf) gives both sharp arc bounds and a simultaneous replacement by abstract fans. In a uniquely triangulated link with six spokes and an aligned central diagonal, all single pairs can work while every abstract triangulation fails some two-pair request. The [exact checker](problems/16-hamiltonian-tetrahedralization/stars/) exhausts all five local fillings of this example and all seven in the general-position obstruction at seven spokes. A suitable exterior order for arbitrary polytopes remains open.

**Four contacts in exact geometry.** The [classification](problems/16-hamiltonian-tetrahedralization/four-passages.pdf) and [polynomial test](problems/16-hamiltonian-tetrahedralization/flat/) decide whether two spanning paths force one pairing of four true triangular contacts on any convex three-polytope admitting a tree mesh with at least two cells. This includes unbounded polygonal facets and all internal coplanarities. For the [nine-vertex example](problems/16-hamiltonian-tetrahedralization/flat/W.json) all 597 meshes exclude the chosen switch, but 84 have an unrestricted Hamiltonian cycle. To use a local switch in a cycle cover, the outside must supply the two complementary paths. More components or a region without a tree mesh require additional arguments.

**Gluing across triangular sections.** The [section theorem](problems/16-hamiltonian-tetrahedralization/section-routing.pdf) characterizes the possible merge of up to four cycles through a single tetrahedron with exterior contacts fixed. It gives a construction on trees of pieces with pairwise nonadjacent designated chambers, under local determinant tests that are automatic in general position. Three neighbors always work. The [85-filling exclusion](problems/16-hamiltonian-tetrahedralization/sections/) for four specified paths is local. The complete twelve-vertex hull admits a 17-cell cycle. The paper also characterizes when four marked facets force one pairing across all meshes of a stacked hull in general position. Polytopes without triangular separators still require a general construction or an all-mesh exclusion.

**Cycle covers in all realizations.** A convex three-polytope has a vertex tetrahedralization admitting a spanning 2-factor in its face dual if and only if some two vertices have no common facet. The [paper](problems/16-hamiltonian-tetrahedralization/cycle-covers.pdf) handles nonsimplicial facets and internal alignments. The complementary case has a Hamiltonian path. At minimum degree four the construction also realizes arbitrary even markings of triangular facets at a suitable vertex. The [exact constructor and verifier](problems/16-hamiltonian-tetrahedralization/covers/) include a ten-cell Hamiltonian cycle on a nine-vertex input where every common apex fails even the cycle-cover test. The unresolved requirement is a single path on all inputs.

**Prescribed boundary transitions.** The [double-cap theorem](problems/16-hamiltonian-tetrahedralization/double-caps.pdf) realizes any even set of boundary contacts on at least five vertices in general position, with two selected faces at every cell. For the empty set this gives a spanning cycle cover. The single-cap gluing criterion also accounts for the pairing of already traversed exterior paths. [Exact programs and certificates](problems/16-hamiltonian-tetrahedralization/joint/) include 29-, 85- and 329-cell cycles on the earlier 14-, 32- and 84-point inputs.

**Apex choice and marked gluing.** The [noncofacial vertex theorem](problems/16-hamiltonian-tetrahedralization/noncofacial.pdf) gives a Hamiltonian tetrahedralization for every convex three-polytope of maximum degree four. It also gives a sufficient condition with arbitrarily large degrees. The [earlier contact theorem](problems/16-hamiltonian-tetrahedralization/marked-contacts.pdf) treats triangular and quadrilateral sections bounded by true edges with off-section degrees at most four. The [pentagonal theorem](problems/16-hamiltonian-tetrahedralization/pentagonal-strips.pdf) treats a path off a true-edge pentagon with one degree-five site and all others of degree four, assuming triangular nonbase facets. It classifies two impossible contact pairs in a nonconvex projected strip family. The enclosing polytopes have traversals. [Checks and remaining obstruction](problems/16-hamiltonian-tetrahedralization/routing/)

**Partial result.** [At most seven vertices meeting every facet exactly once](problems/16-hamiltonian-tetrahedralization/six-vertices.md) also suffice. With [unbounded unique transversals](problems/16-hamiltonian-tetrahedralization/gluing/fully-stacked.md), every pulling apex can fail. [Chains of prismatoids with triangular intermediate rims](problems/16-hamiltonian-tetrahedralization/degree4/belts.md) admit a common-apex path. [Chains of three- and four-sided intermediate rings with arbitrary end facets](problems/16-hamiltonian-tetrahedralization/degree4/belt-frontier.md) admit one using multiple section crossings. The vertices may lie on [any two affine planes](problems/16-hamiltonian-tetrahedralization/two-plane-join.md), including planes cutting the interior and vertices common to both. [At most two vertices of degree above three](problems/16-hamiltonian-tetrahedralization/simple/two-high.md) suffice, with no bound on their degrees. [Every simple convex 3-polytope](problems/16-hamiltonian-tetrahedralization/simple/) admits a vertex-only Hamiltonian tetrahedralization with any one facet prescribed as an endpoint contact. [Proofs and reproducible certificates](problems/16-hamiltonian-tetrahedralization/) cover every convex 3-polytope through 16 vertices. [Every simplicial hull through 29 vertices](problems/16-hamiltonian-tetrahedralization/catalogue/order29.md) is covered by smoothing, triangular attachments and prime certificates. [Four-connected simplicial hulls with at most twelve vertices above degree four](problems/16-hamiltonian-tetrahedralization/degree4/chains.md) are covered at every order. The bound through 28 also covers [one nontriangular facet of arbitrary size](problems/16-hamiltonian-tetrahedralization/specialization/catalogue/order28.md). At every order, a [vertex whose noncofacial vertices induce a graph of total cycle rank at most one](problems/16-hamiltonian-tetrahedralization/descent/inner-unicyclic.md) suffices. A [path through the all-inner facets with an exposed end](problems/16-hamiltonian-tetrahedralization/descent/inner-facet-paths.md) extends this criterion to arbitrarily large cycle rank. An [arbitrary pair of contacts at a four-cell cone star](problems/16-hamiltonian-tetrahedralization/descent/four-spoke.md) is achievable in one local change. At degree five [any two ports work in general position](problems/16-hamiltonian-tetrahedralization/descent/link-triangulation.md), with an [exhaustive local obstruction at alignment](problems/16-hamiltonian-tetrahedralization/descent/locked-pentagon.md). A [degree-five ear insertion](problems/16-hamiltonian-tetrahedralization/degree4/pentagon-rim.md) preserves the old path at a rim apex. Other insertions can [force one exterior cell change per inserted vertex](problems/16-hamiltonian-tetrahedralization/degree4/pentagon_search/chains.md) in every Hamiltonian mesh. A single [degree-three stacking](problems/16-hamiltonian-tetrahedralization/degree4/stack-loss.md) or [degree-four or degree-five insertion](problems/16-hamiltonian-tetrahedralization/degree4/deletion84.md) can eliminate every Hamiltonian cone. [Arbitrarily many consecutive stackings](problems/16-hamiltonian-tetrahedralization/degree4/unbounded-revivals.md) can alternate pulling success while preserving unrestricted paths. A [76-vertex type](problems/16-hamiltonian-tetrahedralization/gluing/shared-seams.md) defeats all cones and admits a 141-cell spanning cycle. Its shared-seam family has [exact distance k−3 from the best cone](problems/16-hamiltonian-tetrahedralization/gluing/shared-seam-distance.md) for k patches. For a [punctured boundary path](problems/16-hamiltonian-tetrahedralization/descent/punctured-bypass.md), restoring the omitted cell has a [sharp four- versus five-sector local threshold](problems/16-hamiltonian-tetrahedralization/descent/punctured-threshold.md). A [forced flip between neighboring apices](problems/16-hamiltonian-tetrahedralization/descent/facet-neighbor-flips.md) gives a vertex mesh when two of them can each traverse the cone minus its cell on the same facet. A [351-vertex stacked extension](problems/16-hamiltonian-tetrahedralization/factors/two-parallel-rounds.md) has minimum parallel flip depth exactly two from the best cone to a Hamiltonian mesh. A Hamiltonian cycle allows [deleting a vertex of mesh degree at most five](problems/16-hamiltonian-tetrahedralization/descent/five-neighbor-deletion.md) or [removing a sole Steiner point of that degree](problems/16-hamiltonian-tetrahedralization/descent/steiner-deletion.md), yielding a vertex-only path and preserving unaffected cells. Every general-position hull has a [cycle extension with linearly many independent degree-four interior points](problems/16-hamiltonian-tetrahedralization/factors/stellar-trail.md). A [matched bipyramid](problems/16-hamiltonian-tetrahedralization/factors/marked-prism.md) absorbs any matching of exterior paths on adjacent facets. Every realization of a [dual matching-expanded prism](problems/16-hamiltonian-tetrahedralization/factors/expanded-prism.md) has a Hamiltonian pulling mesh. For arbitrary convex hulls, [noncofacial vertices characterize planar 2-connected mesh duals](problems/16-hamiltonian-tetrahedralization/obstruction/polygonal-bridges.md), giving a universal traversal with consecutive cells at face-dual distance at most two. For simplicial hulls the best pulling and boundary path-cover numbers [differ by at most one](problems/16-hamiltonian-tetrahedralization/factors/corner-cover.md). The [upper gap occurs at every boundary cover number](problems/16-hamiltonian-tetrahedralization/factors/corner-gap-family.md). A [283-vertex hull](problems/16-hamiltonian-tetrahedralization/factors/corner-gap.md) has a traceable boundary, excludes every Hamiltonian pull, and admits a 523-tetrahedron Hamiltonian cycle. In every realization [one flip from fixed apex 148 suffices](problems/16-hamiltonian-tetrahedralization/factors/traceable-one-flip.md). On simplicial hulls of minimum degree five, [each pull has a strict forward flip adding an edge at any prescribed other vertex](problems/16-hamiltonian-tetrahedralization/descent/degree-three-exits.md). The [exact cone-to-cone distance](problems/16-hamiltonian-tetrahedralization/simple/cone-geodesics.md) gives a [family requiring a linear detour via every Hamiltonian mesh](problems/16-hamiltonian-tetrahedralization/simple/cone-detours.md); its 6,624-vertex member requires at least 16 extra flips. Two integer lifting heights [certify the 560-cell repair](problems/16-hamiltonian-tetrahedralization/simple/two-weights283.md). [On an explicit family](problems/16-hamiltonian-tetrahedralization/simple/owner-growth.md), any set of up to $cV^{1/18}$ vertices misses linearly many tetrahedra in every Hamiltonian mesh, although a regular Hamiltonian cycle exists. For meshes met by any fixed number of vertices the [longest-path fraction can tend to zero](problems/16-hamiltonian-tetrahedralization/simple/owner-shortness.md). Through 26 vertices the results cover [polygonal facets of arbitrary sizes meeting one vertex](problems/16-hamiltonian-tetrahedralization/specialization/polygon-star.md), with all other facets triangular. A [157-cell Hamiltonian cycle](problems/16-hamiltonian-tetrahedralization/gluing/) works on every realization of the specified 84-vertex obstruction to pulling. An [infinite family](problems/16-hamiltonian-tetrahedralization/gluing/family.md) separates unrestricted cycles from pulling path covers of unbounded size. [Common-tip restoration in arbitrary degree](problems/16-hamiltonian-tetrahedralization/degree4/cap-runs.md) uses path parity on the visible triangles. The [cap tree criterion](problems/16-hamiltonian-tetrahedralization/degree4/cap-tree.md) characterizes all prescribed disjoint traversals with those cells retained. [Low-degree insertion](problems/16-hamiltonian-tetrahedralization/degree4/low-degree.md) gives constraints on a smallest counterexample and an exact obstruction to changing only two supporting cells. A [vertex truncation rule and line-cover obstruction](problems/16-hamiltonian-tetrahedralization/transversals/) distinguish face-adjacent traversal from straight traversal. [Flip-distance bounds](problems/16-hamiltonian-tetrahedralization/factors/flip-distance.md) give an exact one-flip repair on the 84-vertex integer example and a linear lower bound on a growing family. [Exact distances from tree duals](problems/16-hamiltonian-tetrahedralization/descent/tree.md) also give examples requiring arbitrarily many flips before a two-path cover can improve. A [sparse interior-edge condition](problems/16-hamiltonian-tetrahedralization/descent/interior-edges.md) gives a Hamiltonian cycle for trees of tetrahedral and bipyramidal pieces. [Four-connected examples](problems/16-hamiltonian-tetrahedralization/factors/prime-pulling.md) require unbounded pulling path covers even without separating triangles. An [eight-vertex seam test](problems/16-hamiltonian-tetrahedralization/gluing/seam.md) rules out direct induction with an unrooted path and a cycle. [Capped octahedral chains](problems/16-hamiltonian-tetrahedralization/gluing/octahedral-chain.md) have an exact unbounded minimum number of separating triangles omitted by every Hamiltonian mesh, and a sharp tradeoff with collapsing cells under perturbation. A [266-cell chronological placing path](problems/16-hamiltonian-tetrahedralization/hard-search/placing.md) works on the integer 84-vertex pulling obstruction. [Placing obstructions](problems/16-hamiltonian-tetrahedralization/hard-search/interval.md) exclude every chronological order on 14 vertices and every two-ended prefix extension on 32. The [exact minimum cell count on stacked polytopes](problems/16-hamiltonian-tetrahedralization/descent/minimum-size.md) implies a worst case of 2n−Θ(log n) cells even in this class. An [exact common-apex criterion](problems/16-hamiltonian-tetrahedralization/simple/trails.md) uses a spanning trail through the original facets avoiding that apex. A [346-vertex example](problems/16-hamiltonian-tetrahedralization/simple/two-hit.md) excludes every Hamiltonian mesh covered by two vertices yet admits a regular Hamiltonian cycle. A [2,840-vertex example](problems/16-hamiltonian-tetrahedralization/simple/three-hit.md) similarly rules out every three-vertex hitting set for a Hamiltonian mesh. A [projected disk characterizes all meshes covered by a fixed nonadjacent pair](problems/16-hamiltonian-tetrahedralization/simple/membranes.md) on a simplicial hull. An [exact minimum for every pair of prescribed facets on a planar-rim bipyramid](problems/16-hamiltonian-tetrahedralization/descent/rim-distance.md) and an [all-mesh count for omitted triangular sections](problems/16-hamiltonian-tetrahedralization/descent/section-count.md) quantify the cost of joining pieces. For [triangle-free skeletons](problems/16-hamiltonian-tetrahedralization/simple/girth.md), a Hamiltonian cone exists when [all facets have at least five sides](problems/16-hamiltonian-tetrahedralization/simple/separating-squares.md) or [at most two facets exceed five sides](problems/16-hamiltonian-tetrahedralization/simple/two-large.md). The [algebraic decision program and rational-search bounds](problems/16-hamiltonian-tetrahedralization/specialization/irrational/) cover nonrational labeled order types and include a Hamiltonian inscribed extension of every planar point configuration. The [exact Steiner-point minimum for a prescribed apex](problems/16-hamiltonian-tetrahedralization/simple/steiner-cost.md) is attained by original-edge midpoints, and [positive exterior extensions](problems/16-hamiltonian-tetrahedralization/specialization/extension-hull.md) preserve all original coordinates. Every [general-position hull has a vertex-only mesh with a closed spanning trail](problems/16-hamiltonian-tetrahedralization/factors/collapsible.md) visiting each cell at most twice. A [sharp flip-distance formula](problems/16-hamiltonian-tetrahedralization/factors/patch-family.md) gives $k-3$ for a $21k+2$-vertex family in every realization. The [seven-interior-edge theorem](problems/16-hamiltonian-tetrahedralization/factors/seven-edges.md) excludes simplicial counterexamples admitting a vertex mesh with at most $n+4$ cells on $n$ vertices. The same seven-edge existence bound holds with [one polygonal facet of arbitrary size](problems/16-hamiltonian-tetrahedralization/factors/one-polygon-seven.md). On arbitrary hulls [five interior edges suffice](problems/16-hamiltonian-tetrahedralization/factors/rank5-cell.md), so an $n$-vertex counterexample needs at least $n+3$ cells in every mesh. At six edges [all distributed ranks suffice](problems/16-hamiltonian-tetrahedralization/factors/six-assembly.md); inside the bridgeless case the [block test](problems/16-hamiltonian-tetrahedralization/factors/six-blocks.md) together with the [marked leaf calculation](problems/16-hamiltonian-tetrahedralization/factors/six-leaf.md) leaves only two-connected duals with [more than five branch cells](problems/16-hamiltonian-tetrahedralization/factors/six-five-branches.md). On [arbitrary polygonal hulls](problems/16-hamiltonian-tetrahedralization/descent/polygonal-bipyramids.md), a mesh in which no cell contains two interior edges suffices without a size bound. For [one polygonal facet of arbitrary size](problems/16-hamiltonian-tetrahedralization/specialization/single-polygon-cycle.md), a Hamiltonian triangulated boundary suffices and six interior edges guarantee existence. On arbitrary hulls, an [exterior path cover at one facet](problems/16-hamiltonian-tetrahedralization/specialization/mixed-facets.md) suffices. [Pendant-ring deletion and restoration](problems/16-hamiltonian-tetrahedralization/descent/pendant-fan.md) give rank-independent restrictions on a vertex-minimal counterexample. [Three true facets covering the vertices](problems/16-hamiltonian-tetrahedralization/three-bases/) suffice regardless of whether they meet. The boundary-cycle guarantee on simplicial hulls is sharp at six interior edges. The [seven-edge corridor proof](problems/16-hamiltonian-tetrahedralization/factors/seven-corridor.md) excludes every partition across two or more positive-rank chambers. Even when the unique minimum mesh is a cone and Hamiltonicity costs just one more cell, the [cheapest Hamiltonian cone can approach twice the optimum](problems/16-hamiltonian-tetrahedralization/catalogue/pulling-ratio.md). [Cactus duals](problems/16-hamiltonian-tetrahedralization/factors/cactus.md) also give existence without a size bound. The unrestricted question remains open here.

**Source:** [TOPP 29](https://topp.openproblem.net/p29).

<a id="m17"></a>

### 17. Slope number at maximum degree four

**Result folder:** `problems/17-degree-four-slopes`.

**Question.** Is there an absolute constant $C$ such that every finite simple graph of maximum degree at most four has a straight-line drawing using at most $C$ slopes?

**Drawing conventions.** Vertices are distinct; no edge passes through a nonincident vertex; edge crossings are allowed. The bound is universal, but the actual slope set may depend on the graph.

**Resolution.** The alternatives are a universal bound or a family with unbounded slope number. Planar-only drawings or a requirement to use one fixed universal slope set would change the question.

**Partial result (2 December 2026).** A [twelve-vertex 4-regular graph](problems/17-degree-four-slopes/) requires exactly six slopes. The existence of an absolute bound remains open. A [single rational palette suffices at bounded treewidth](problems/17-degree-four-slopes/tree-partitions.md), and [48 slopes suffice for two commuting generators](problems/17-degree-four-slopes/commuting-factors.md). [Polynomial growth and the remaining components](problems/17-degree-four-slopes/growth.md) [High-girth expanding covers with four prescribed directions](problems/17-degree-four-slopes/four-slope-covers.md). [Matching reduction and bounded-size case](problems/17-degree-four-slopes/matching-reduction.md). [Sharp six-incidence terminal bound](problems/17-degree-four-slopes/subcubic-terminals.md) and [14 directions for the permutation chains](problems/17-degree-four-slopes/permutation-redraw.md). [Connected rational five-palette pin](problems/17-degree-four-slopes/five-palette-pin.md). [Six-slope parameter criterion and degree bounds](problems/17-degree-four-slopes/palette-limits.md). [Bipartite quartic example requiring five](problems/17-degree-four-slopes/bipartite-palettes.md). [Twelve vertices are necessary and sufficient to force six slopes](problems/17-degree-four-slopes/eleven-vertices.md). [Fixed-palette path extensions](problems/17-degree-four-slopes/long-paths.md). [Both minimum-order obstructions](problems/17-degree-four-slopes/twelve-vertices.md). [Graphs without admissible quartic splits](problems/17-degree-four-slopes/splitting.md). [A common palette for iterated vertex truncations](problems/17-degree-four-slopes/iterated-truncations.md). [Reduction to K₄-free graphs](problems/17-degree-four-slopes/clique-free.md). [Quartic completion and sparse inputs](problems/17-degree-four-slopes/regular-completion.md). [Reduction to 4-edge-connected quartic components](problems/17-degree-four-slopes/four-edge-connected.md). [Simultaneous K₄-free and 4-edge-connected reduction](problems/17-degree-four-slopes/combined-reduction.md). [Fixed-position inverse splits](problems/17-degree-four-slopes/fixed-splits.md). [Linear vertex movement in general position](problems/17-degree-four-slopes/general-position-splits.md). [Terminal rigidity and its full range on 17 slopes](problems/17-degree-four-slopes/generic-terminals.md). [Sixteen slopes for terminal matchings of span at least four](problems/17-degree-four-slopes/permutation-redraw.md#sixteen-slopes-for-a-matching-with-consecutive-endpoints). [Product obstruction with a common 12-slope drawing](problems/17-degree-four-slopes/permutation-redraw.md#a-limit-on-the-cartesian-product-method). [Three- and four-port gluing](problems/17-degree-four-slopes/port-gluing.md). [Five slopes for all 31 triangle-free quartics of order thirteen](problems/17-degree-four-slopes/thirteen-triangle-free.md). [Crossing insertions and cutwidth](problems/17-degree-four-slopes/crossing-splits.md).

**Source:** [Original cited slope-number paper](https://domotorp.web.elte.hu/cikkek/slope_new_final.pdf).

<a id="m18"></a>

### 18. Qubit minimum-output-entropy additivity

**Result folder:** `problems/18-qubit-entropy-additivity`.

**Question.** For every qubit-to-qubit completely positive trace-preserving map $\Phi$, including nonunital maps, and every finite-dimensional channel $\Omega$, is

```math
S_{\min}(\Phi\otimes\Omega)=S_{\min}(\Phi)+S_{\min}(\Omega),
\qquad S_{\min}(\Lambda)=\min_\rho S(\Lambda(\rho))?
```

Here $S$ is von Neumann entropy.

**Resolution.** A proof covers arbitrary finite-dimensional partners. A counterexample supplies valid finite channels and an input giving a rigorously certified strict violation, including valid bounds for the individual minimum-output entropies. Heuristic individual minima do not certify a violation. Two-qubit-only, unital-only or Rényi-entropy results address narrower or different questions.

**Source:** [QIQC open-problem record](https://qiqc-op.com/problem/op_eba8dda5ff69d0f2/).

<a id="m19"></a>

### 19. Efficient convex tiles for the integer lattice

**Result (December 2, 2026).** The answer is negative. The [proof](problems/19-integer-lattice-tiles/paper.pdf) gives an explicit lower bound of $1.41912764\ldots$ for the limiting inferior of the surface-area ratio. [Source, reproduction and verification scope](problems/19-integer-lattice-tiles/).

**Question.** Do convex bodies $K_n$ tile $\mathbb R^n$ by translations in the fixed lattice $\mathbb Z^n$, with disjoint interiors, while

```math
\frac{\operatorname{area}(\partial K_n)}
{\operatorname{area}(\partial B_n)}\longrightarrow\sqrt2,
```

where $B_n$ is a Euclidean ball of the same volume as $K_n$?

**Scope and resolution.** Preserve convexity, Euclidean boundary area and the fixed integer lattice in every dimension. The varying-lattice result identified in the supplied plan does not settle Novaga–Song Question 16. A resolution is such an asymptotic family with proof, or a proof that no such family exists.

**Source:** [Novaga–Song, Question 16](https://arxiv.org/html/2611.34898v1).

<a id="m20"></a>

### 20. Research engine

**Purpose.** Turn a demonstrated recurring bottleneck from the actual investigations, including failures, into a small reusable algorithm for a defined problem class. The engine is evaluated against direct Codex use at comparable resources and against removal of its distinctive algorithm.

**Evidence.** Held-out prospective results are distinct from retrospective replay of earlier work. A supported benefit, a limitation or a negative result is a legitimate methods outcome. Earlier discoveries retain their actual provenance; building the engine later does not make it their original discoverer. The executable goal specifies code, evaluation, Lean scope, paper/PDF and publication outputs.

<a id="m21"></a>

### 21. Hebbian learning stability

**Source links:** <https://arxiv.org/html/2601.13170v1> · <https://lefttosolve.com/p/aist-hebbian-antihebbian-global-stability>

```text
/goal Prove or refute the general-timescale convergence conjecture in Lipshutz and Lipshutz, Section 7: https://arxiv.org/html/2601.13170v1.

Extend Theorem 1's almost-everywhere convergence to the principal-subspace equilibrium set from tau=1/2 to every 0<tau<=1/2, preserving the original ODE, initial-condition domain and spectral-gap hypothesis. A single exceptional trajectory does not refute an almost-everywhere claim; establish a positive-measure set of failures or another rigorous contradiction to the exact statement. Independently audit Section 5's gradient and dissipation identities and the endpoint proof before extending them. Recheck novelty and https://lefttosolve.com/p/aist-hebbian-antihebbian-global-stability before starting.

Work in nazeeh111/open-mathematics under problems/21-hebbian-learning-stability. Deliver a rigorous resolution, independently checked evidence, and pursue Lean 4 verification without sorry or unsupported axioms. For a resolution, write a LaTeX research paper and compiled PDF. Update the source plan and index, disclose actual human/AI contributions and verification gaps, commit and push, and link verified results from nazeeh111.github.io. Stop at a verified resolution, prior resolution, budget limit or exhaustion of credible approaches; label partial work accurately.
```

<a id="m22"></a>

### 22. Multi-unit prophet inequality

**Source links:** <https://ordos-problems.github.io/api/problems.json> · <https://arxiv.org/html/2205.00588> · <https://www.evidencepress.org/releases/iid-multiunit-prophet-limits/>

```text
/goal Resolve ORdős Problem 58: is the optimal worst-case k-unit IID prophet ratio nonincreasing in the arrival horizon T for every fixed integer k>=1 and T>=k?

For known IID nonnegative values with finite positive mean, define val(k,T) as the infimum over laws of the ratio of optimal expected irrevocable online reward (at most k selections) to expected sum of the k largest of T draws. Prove val(k,T+1)<=val(k,T) universally or certify a finite violation. Use Jiang–Ma–Zhang's exact finite-horizon characterization, not a particular policy, discretized LP without error bounds, fluid benchmark or asymptotic limit. Investigate adjacent-horizon couplings and certified primal/dual bounds.

Sources: https://ordos-problems.github.io/api/problems.json (ORDOS-058); https://arxiv.org/html/2205.00588; https://www.evidencepress.org/releases/iid-multiunit-prophet-limits/.

Recheck exact novelty before work and publication. Deliver a rigorous argument, reproducible certificates, Lean 4 verification of the exact result where feasible with gaps explicit, and a referenced LaTeX paper/PDF. Respect the research budget; preserve labeled partial progress. Save in nazeeh111/open-mathematics, update its index, commit and push; link verified results from my existing portfolio.
```

<a id="m23"></a>

### 23. Polynomial-time proper learning of decision trees

**Conditional barrier established in public work.** [Molei Wang, Theorem 1.1 and Appendix B](https://github.com/Lixiaoyiao/learning-theory-lean/blob/cb1a551860214020d9894b7d89ecf31aeef668ca/papers/09_cost_of_returning_decision_tree.pdf) gives a reduction from Boolean constraints and a grid-clique consequence, including a SAT specialization at the same running time. The [audit](problems/23-decision-tree-learning/prior/) records both versions and an [independent replay](https://github.com/nazeeh111/open-mathematics/actions/runs/49798206356/job/153423161626). Credit this result in any discussion of the general problem. The separate proofs and stronger target restrictions are described below.

**Conditional hardness under one hypothesis.** The [paper](problems/23-decision-tree-learning/direct/direct-sat.pdf) proves that a randomized polynomial-time solution to [Blanc, Lange, Qiao and Tan’s Open Problem 1](https://proceedings.mlr.press/v178/open-problem-blanc22a.html) yields one-sided search for exact 3-SAT in $2^{O(m/\log m)}\operatorname{poly}(|F|)$ time on $m$ variables. On satisfiable instances and good draws, an accurate explicit output yields a cover, then a satisfying assignment checked against the original formula. This works for any polynomial number of output leaves. All adaptive queries use one public oracle and all error probabilities use the uniform cube.

[Li’s Hypothesis 2.14](https://hexagonmath.org/pdf/2610.00613v2#page=11) at $C=3/4$ excludes this running time after splitting long clauses. The [earlier proof](problems/23-decision-tree-learning/barrier/uniform-learning.pdf) also needed a small-soundness linear-size Label Cover conjecture. The [direct proof](problems/23-decision-tree-learning/direct/direct-sat.tex) bypasses it. The [first logarithmic-depth paper](problems/23-decision-tree-learning/log-depth/log-depth.pdf) fixes the realizing depth at $\log_2 n$ independently of the output exponent. This holds for balanced targets with $s=n$, tolerance $1/n$ and any explicit polynomial-size output tree. An exact unambiguous DNF, the full Walsh expansion and the two multilinear polynomials may be given together. The conclusion extends to labeled affine partitions. The threshold of three for balanced mean depth now uses only the single assumption.

The [new learner](problems/23-decision-tree-learning/quadratic/code/nonadaptive.py) uses $2^{O(w)}\log(n+2)$ deterministic nonadaptive membership queries for targets admitting an unambiguous DNF of width at most $w$. The formula may be hidden. It compiles an exact ordinary tree of depth at most $w(w+1)/2$ in time $2^{O(w^2)}\operatorname{poly}(n)$. At error $1/n$ the polynomial-time threshold is $w=O(\sqrt{\log n})$, in the sense of fixed versus diverging multiples and conditional on Li for the lower bound. The [verification record](problems/23-decision-tree-learning/quadratic/verification.md) distinguishes the adaptive program, the existence of a universal query table, and the construction time.

**Current monotone-target question.** The [deterministic membership learner](problems/23-decision-tree-learning/gate-rank/) returns a polynomial-size ordinary tree for every increasing target with $L\le s$ leaves at optimum. With $H$ the total extremal-point count, the [new guarantee](problems/23-decision-tree-learning/gate-rank/profiles.pdf) is polynomial through $L-H\le 2^{O(\sqrt{\log(2+ns/\epsilon)})}$. A separate [formula algorithm](problems/23-decision-tree-learning/gate-rank/monotone.pdf) allows logarithmically many classes per gate and bounds rank without a depth factor. The [remaining time gap](problems/23-decision-tree-learning/gate-rank/research.md) includes the cost of trying many first tests in the partial-label search. The [adversarial examples](problems/23-decision-tree-learning/gate-rank/greedy.pdf) exclude broad greedy rules. The [reduction audit](problems/23-decision-tree-learning/gate-rank/literature.md) explains why the signed SAT targets above cannot simply be reused.

[Forgetting tests](problems/23-decision-tree-learning/gate-rank/restrictions.pdf). Let $q(S)$ be the minimum probability that an exact tree reads every coordinate in $S$ under uniform inputs. These numbers sum to at most $s$ and can be estimated for small sets. A sufficient condition is a comparison tree whose residuals are approximated by restrictions to unions of constantly many sets of inverse-polynomial $q$, with at most $\epsilon/4$ total discrepancy weighted by node probabilities. Determine whether some such comparison always exists, allowing a polynomial increase in tree size. The paper separates restrictions describing a remaining function from the actual queries on its path.

[Learning by substitution](problems/23-decision-tree-learning/hierarchies/). A dominant test can stand for an entire disjoint block. Counting two-leaf subtrees of an arbitrary comparator controls the expansion cost, even with overlapping branches. Pairs of opposite minimal certificates provide an alternative way to pay for groups of tests. Determine how to allow a pair to survive in several child cells without losing a polynomial bound over the whole search. The bipartite graph in Proposition 10.2 rules out requiring one surviving cell per pair at every split.

[Comparisons and the locations of tests](problems/23-decision-tree-learning/comparisons/). A bounded number of approximate comparison lists suffices for a sample-only learner. A small set of earlier answers can distinguish a pivotal occurrence even with many recurrences. Enumerating all short filters fails on some disjoint conjunctions, for which grouping by transpositions gives a polynomial algorithm. Seek a polynomial family of admissible tests for increasing functions that have neither bounded comparison width nor a small table of group counts.

[Monotone target milestone](problems/23-decision-tree-learning/monotone/). For fixed $d$, arbitrary increasing read-once gates of arity at most $d$ can be mixed with unbounded thresholds. The learner identifies either kind from membership queries and converts the formula to an explicit tree in polynomial time under the size promise. The next obstacle is to replace the disjoint gate decomposition in the testing and rank arguments for general increasing targets.

[Random shifts and monomial counts](problems/23-decision-tree-learning/random-shifts/) determine the worst probability that adaptive fair answers leave a function requiring $d$ or more pins at zero. For $s\ge2d$ the order is $\min\{1,s(2/3)^d/\sqrt d\}$. The finite estimate gives a procedure that trains a compact tree evaluator from a single batch and a proof of a nonadaptive tester. Splitting by approximate maximum monomial count after arbitrary Boolean shifts can require $2^{\Omega(\log^2 s)}$ explicit leaves even at fixed accuracy. This lower bound concerns a restricted rule. The [conditional result for unrestricted explicit output](problems/23-decision-tree-learning/prior/) is due to Wang.

[Short descriptions](problems/23-decision-tree-learning/descriptions/) give a tree output bound and a separate threshold for finding one reliable polynomial region. The target is a masked parity of signed terms, with the complete binary polynomial supplied. At inverse-size error the leading log leaf coefficient in the growing-description regime with vanishing relative intersections is $2\ln 2$ under RGCH. [Finite checks and scope](problems/23-decision-tree-learning/descriptions/verification.md) distinguish the sharp constants in the written proof from the Lean-verified search and counting results. The constant for general intersections, the exact boundary of the leakage correction and the fixed-error question under exact grid clique remain open here.

[First-match counts and path decoding](problems/23-decision-tree-learning/first-match/) give an exact majorization law and a limit on strengthening the reduction. For common test coordinates, a short candidate list obtained before final checking and the stated density condition, the required pin length is of order $q\log Q/\log q$ for $q$ rows of $Q\ge q$ possible values. [Theorem 5.1](problems/23-decision-tree-learning/first-match/matches.pdf) allows small errors. A route to a smaller exponent must change at least one of these conditions. The law does not bound reductions using several paths jointly. [Scope and replay](problems/23-decision-tree-learning/first-match/verification.md)

[Maximum-degree splits](problems/23-decision-tree-learning/near-top/) close the earlier strict-rule gap. At depth $D$ the sharp log leaf cost is $\Theta(\min\{n,D^2/(g+1)\})$ with additive slack $g$ and even at exponentially small advantage in the stated range. [Theorem 1.2](problems/23-decision-tree-learning/near-top/peak.pdf) includes relative slack tending to zero. [The verification record](problems/23-decision-tree-learning/near-top/verification.md) gives the fieldwise and probability checks. Remaining questions include the last parity step with no exceptions and positive relative slack, and how to lower degree efficiently when the realizing tree is hidden. Applying the rule after a preliminary approximation avoids this particular lower bound.

[Degree-based splits](problems/23-decision-tree-learning/degree-splits/) give a sharp structural bound. At advantage $2^{-u}$ and a fixed exception fraction $0<\lambda<1$, the worst-case log leaf count is of order $\min\{n,D(1+\log_H(D/u))\}$ for $H\ge2$ and integers $1\le u\le D/2$. Each split may use a different field. The [verification](problems/23-decision-tree-learning/degree-splits/verification.md) distinguishes the proved simulation from the lower-bound ingredients. The remaining algorithmic issue is how to find a cheap way of lowering degree when the realizing tree is hidden. Requiring the resulting tree to follow this rule on the original target would already impose the lower bound.

[Weak prediction](problems/23-decision-tree-learning/weak-advantage/) strengthens Wang’s Theorem D.1 for approximate constraint satisfaction. A learner can be given a short parity of terms and allowed a tiny advantage, even with affine output. The weighted estimate also gives a tradeoff with the required fraction of constraints. The [formal checks](problems/23-decision-tree-learning/weak-advantage/verification.md) include the simultaneous rank bound and the product estimate under dependent inputs. A fixed-error consequence from the exact grid-clique assumption remains open.

[Learning near maximum influence](problems/23-decision-tree-learning/stability/) gives matching global and local time exponents under separate deficit conditions and randomized grid-clique hardness. The global algorithm uses a stability inequality for signed parities. Its [formal verification](problems/23-decision-tree-learning/stability/verification.md) includes finite tree search, local success and exact adaptive simulation. The new manuscript also bounds the optimal least influence for dimensions between the exact equality cases.

The [few-variable theorem](problems/23-decision-tree-learning/few-inputs/) gives the global exponent $\min\{tw^2,D\log h\}$ in the stated parameter range under randomized grid-clique hardness. With $Dh$ relevant variables and depth $D$, bounded $h$ gives polynomial time in $2^D$. The conditional exclusion allows $h$ to diverge arbitrarily slowly and the minimum influence to approach the average upper bound. The [finite Lean checks](problems/23-decision-tree-learning/barrier/lean/PoolAcceptance.lean) cover simultaneous parity prescriptions, uniform output counts and an influence bound. The complete reductions are paper proofs.

The [bounded-overlap result](problems/23-decision-tree-learning/bounded-overlap/) permits arbitrary postprocessing of the matches of hidden terms, with at most $t$ true at any input. An exact learner has depth bound $tw^2$ for term width $w$, improved to a bound with asymptotic leading constant $e/4$ for the whole-block strategy. The [finite program](problems/23-decision-tree-learning/barrier/lean/OverlapAcceptance.lean) is checked in Lean. The paper gives corresponding conditional time exponents in a specified range. Its two-copy construction allows either output polarity at binary degree $D^{o(1)}$ and error $2^{-D^{o(1)}}$. The rates, balance and information supplied are in Theorem 1.3 and Corollary 1.4.

The [certificate and normal-form paper](problems/23-decision-tree-learning/normal/) measures the information in all short inclusion-minimal certificates. It gives an exact extremal recurrence in terms of tree depth, a weighted bound by binary degree and a deterministic enumeration algorithm. For hidden unambiguous DNFs of width $w$, exact DNF output takes $2^{O(w\log(w+1))}\operatorname{poly}(n)$ time. Under randomized grid-clique hardness, this exponent is necessary in the specified range even for approximate formula output with free choice of polarity. The corresponding tree hardness reaches $w^2=O(D\log D)$ when $D=\log_2 n=o(w^2)$. It survives access to the formula, all three expansions and the full list of primes through width $w$. The [finite comparison](problems/23-decision-tree-learning/normal/verification.md) also isolates the mean and single-input counts of sufficient reasons.

The [disjoint XOR paper](problems/23-decision-tree-learning/profile/) gives a reduction from unrestricted targets to balanced trees with almost all bits relevant at cubic powers of two. It determines the optimal simultaneous approximation error up to constants at every dimension, with a limiting curve and a [twelve-leaf construction](problems/23-decision-tree-learning/profile/code/phase.py). The [Lean transfer](problems/23-decision-tree-learning/barrier/lean/ProfileAcceptance.lean) proves the $47/64$ success count for two independent attempts. The [earlier kernel replay](https://github.com/nazeeh111/open-mathematics/actions/runs/49512526298/job/152430682656) checked 1,793 safe declarations across 71 project modules. The [one-batch proof](problems/23-decision-tree-learning/barrier/lean/GateAcceptance.lean) concerns short rankings and affine forcing. The three-level argument and machine-time implications are paper proofs.

Unconditional complexity and constant-error learning remain open. The raw branch of the logarithmic-depth construction is positive with vanishing probability, so predicting zero there and using the known threshold elsewhere defeats constant-error extraction. The [width theorem](problems/23-decision-tree-learning/quadratic/quadratic.pdf) now gives depth at most $\log_2 n$ even for partitions into graphs of arbitrary nonlinear functions with declared pivot sets. [Logarithmic-depth checks](problems/23-decision-tree-learning/log-depth/verification.md) · [Formal and computational checks](problems/23-decision-tree-learning/direct/verification.md) · [Source audit](problems/23-decision-tree-learning/direct/literature.md) · [Mixed-depth obstruction](problems/23-decision-tree-learning/direct/mixed-depth.md)

#### Earlier results

[Hidden degree backdoors](problems/23-decision-tree-learning/degree-backdoors.pdf). A polynomial-time proper learner for constant residual binary degree and logarithmically many hidden selector variables, with inverse-polynomial tolerance in the selector count, a reduction placing arbitrary learning far outside this promise, and the fixed-error satisfaction-tree cost of a one-backdoor SAT family. The [deadline compiler and multiplexer reduction](problems/23-decision-tree-learning/xor-deadlines.pdf) learn targets near disjoint XORs and show that general learning reduces to targets far from such decompositions. Section 5 gives two-sided size bounds for repeated address padding and specifies the change in error. The [local certificate paper](problems/23-decision-tree-learning/conflict-hints.pdf) bounds the cost of a certificate found by queries and shows where its coordinates can miss the paths of an accurate tree.

[Weighted Hitting Set extraction](problems/23-decision-tree-learning/paper.pdf). A common low-defect weighting gives a short hitting frequency directly from membership queries. A greedy union also extracts a short hitting set from inverse-polynomial individual biases. General learning reduces to instances with vanishing pointwise bias that defeat a growing number of Fourier supports.

[Coordinate pinning](problems/23-decision-tree-learning/coordinate-pinning.pdf). Accurate global restrictions can need exact depth of order $\log^2(s)/e$ and exponential Fourier support. Three coordinated probes recover a shallow tree on the explicit example. A second reduction from general learning requires logarithmic communication at constant error across every balanced cut.

[Average depth and greedy induction](problems/23-decision-tree-learning/average-depth.pdf). A guarded example contradicts the mixed-depth size bound of ICML 2026 Theorem 1.1. Arbitrary precision at inverse-polynomial excess over depth two suffices for unrestricted learning. For excess-to-error ratio $R\ge1$, the learner costs a polynomial times $\exp(O(R\log(R+2)))$. Allowing any fixed positive power of dimension as the ratio already encompasses the full problem by randomized padding.

[Recovering nonlinear routing paths](problems/23-decision-tree-learning/spectral-paths.pdf). A sensitivity set and its Fourier neighbors reveal routing tests under the distinct parity-label and neighborhood hypotheses. Every instance reduces to one with no nearby supported frequency on most inputs after any logarithmic restriction. Learning this promised class remains open.

[Hardness for overlapping witnesses](problems/23-decision-tree-learning/overlapping-search.pdf). Multicolored Clique reduces to finding a high-coverage tree in an explicit cover with a promised short exact search tree. Sampling a short-tree selector would already find a clique. The edge-deletion argument also rules out approximate public simulation of its indexed-parity oracle under the same hypothesis. Section 7 bounds when Boolean queries alone can find an edge that every accurate tree must test.

[Certified cell-search consequence](problems/23-decision-tree-learning/cell-search.pdf). A general Boolean learner would give a polynomial construction of high-coverage, one-sided clause-search trees on explicit hitting partitions with short exact trees. Known exact automatability hardness leaves this promise unresolved. Selecting the first valid position in a fixed order can require superpolynomially many leaves even with a singleton hitting set.

[Tolerant spectral values](problems/23-decision-tree-learning/tolerant-spectrum.pdf). Identical Fourier magnitudes can give approximate tree-size rates 3 and 3.5 per XOR copy, ruling out magnitude-only estimates for the tree-value reduction. The exact YES budget caps the exponent gap obtainable by XOR and parity padding.

[Common-tree projection study](problems/23-decision-tree-learning/diagonal-projections.pdf). A tolerant estimator with any fixed multiplicative leaf-budget slack would suffice for general weakly proper learning. Separate local size verdicts fail even with that slack at constant error.

[Fourier compilation bound](problems/23-decision-tree-learning/fourier-compilation.pdf). Degree and explicit Fourier list length alone cannot bound ordinary tree size polynomially at constant uniform error.

[Verified partial result](problems/23-decision-tree-learning/) · [Paper](problems/23-decision-tree-learning/paper.pdf). The exact frontier for equivariant extensions limits one coding reduction strategy. A [second paper](problems/23-decision-tree-learning/adaptive-greediness.pdf) rules out the early-wide, late-narrow influence schedule at fixed error and bounds pruning polynomially many independent randomized split proposals. Its coded-address comparison separates logarithmic-depth purity lookahead from an exact polynomial-time learner on that family. A related construction defeats lookahead based on the remaining spectral norm. A [joint-query algorithm](problems/23-decision-tree-learning/joint-queries.pdf) learns the hidden-variable family witnessing that bound, with a superpolynomial search on addressing functions. An [address-mask reduction](problems/23-decision-tree-learning/address-mask.pdf) proves that learning with persistent relevance and distinguishable coordinate pairs already suffices for arbitrary targets.

**Source links:** <https://arxiv.org/html/2206.14431> · <https://arxiv.org/abs/2109.00637> · <https://arxiv.org/html/2409.13096> · <https://arxiv.org/abs/2605.12983>

```text
/goal Resolve Open Problem 1 of Blanc–Lange–Qiao–Tan (COLT 2022): https://arxiv.org/html/2206.14431.

Given membership-query access to any Boolean function on n variables representable by a decision tree with at most s leaves, construct a randomized algorithm running in poly(n,s,1/epsilon) time that outputs a decision tree with uniform-distribution error at most epsilon with probability at least 2/3, or establish an applicable hardness barrier under explicit complexity assumptions. Allow weakly proper output; do not substitute an improper hypothesis, distribution-free hardness, or restricted target class. Compare the almost-polynomial baseline https://arxiv.org/abs/2109.00637 and uniform-distribution limitations of https://arxiv.org/html/2409.13096; recheck recent work including https://arxiv.org/abs/2605.12983.

Recheck open status and novelty. Develop a proof of correctness, error, query and runtime bounds or a rigorous reduction. Deliver reproducible implementation/tests where relevant, Lean 4 verification with exact scope and gaps, referenced LaTeX paper/PDF for a new result, and clearly labeled partial results at the budget limit. Save in nazeeh111/open-mathematics, update the index, commit and push; link verified results from my existing portfolio.
```

<a id="m24"></a>

### 24. P versus NP

Determine whether every language accepted in nondeterministic polynomial time has a deterministic polynomial-time decider in the standard Turing-machine model. Either a uniform polynomial-time algorithm for an NP-complete language or a proof that some NP language has no such decider resolves the target. For an algorithm, all bit operations, reductions and parameter dependencies must fit a single worst-case polynomial. Audit each formalization against the machine statement.

**Research status (29 November 2026).** The problem remains open. The [investigation](problems/24-p-vs-np/) gives width and database-length bounds for the robust retrieval primitive appearing in a subexponential SAT algorithm. The [decision audit](problems/24-p-vs-np/decision-statistics.md) rules out truncated violation moments alone and relates fixed-weight approximation on distinct 3-clauses to the full decision problem. The [direct retrieval bound](problems/24-p-vs-np/direct-retrieval.md) forces exponentially many hints at the proposed polynomial parameter scale on expander request graphs. Pinning vertices gives a polynomial-time SAT decision family with exponential fixed-layout representation cost. The [history audit](problems/24-p-vs-np/succinct-histories.md) distinguishes existence of small computation histories from efficient compilation. The [Lean checks](problems/24-p-vs-np/lean/) cover retrieval injectivity, explicit parameter arithmetic, signed-cycle witnesses and the finite identity-transition test.

[Cook's official statement](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf) · [Mazor–Pass, ECCC TR26-347](https://eccc.weizmann.ac.il/report/2026/347/)

<a id="m25"></a>

### 25. AME(8,6) on eight six-level systems

**Question.** Does there exist a unit vector $\psi\in(\mathbb C^6)^{\otimes8}$ such that $\operatorname{Tr}_{S^c}(|\psi\rangle\langle\psi|)=I_{1296}/1296$ for every four-element subset $S$ of the parties?

**Scope and resolution.** An existence proof must establish normalization and every marginal identity exactly. An impossibility proof must apply to arbitrary pure states, including states outside the graph-state and stabilizer classes.

**Partial results (3 December 2026).** [Distinct graph-label differences](problems/25-ame-8-6/graph-differences.md) exclude arbitrary binary couplings on graphs with varying balanced cross rank. A [component divisibility test](problems/25-ame-8-6/graph-differences.md#minimal-supports-with-repeated-differences) also excludes every single-label replacement of a ternary plane on the benchmark graph. [Two-site erasure equations](problems/25-ame-8-6/graph-differences.md#nondegenerate-quadratic-displacements-force-an-impossible-binary-code) exclude all 162 tested nondegenerate quadratic displacements modulo constant shifts. The [full function enumeration](problems/25-ame-8-6/graph-differences.md#exhausting-all-functions-in-the-chosen-displacement-direction) and a [two-branch swap bound](problems/25-ame-8-6/graph-differences.md#a-two-branch-swap-bound-excludes-every-unique-difference) leave 729 of 6,561 supports in that direction. Their [polynomial classification](problems/25-ame-8-6/graph-differences.md#structure-of-the-729-surviving-supports) identifies all 648 surviving cubics as two-label departures from planes. A [binary array obstruction](problems/25-ame-8-6/binary-array-parity.md) forces at least one branch past minimal support, and the [single-branch support gap](problems/25-ame-8-6/small-branch.md) raises its required support to 24. [Stabilizer-basis occupancy](problems/25-ame-8-6/fibres.md#an-odd-rank-binary-support-with-one-arbitrary-remaining-ray) and [logical ray rank tests](problems/25-ame-8-6/trit_six.md#schmidt-ranks-forced-on-individual-logical-rays) constrain the nine-dimensional ternary sector. The occupancy obstruction also gives an [explicit gap for unequal Schmidt weights](problems/25-ame-8-6/fibres.md#unequal-schmidt-weights-and-a-finite-gap). A [normalized tensor](problems/25-ame-8-6/trit-sphere.md) has full Schmidt rank and purity below $1/856$ on all balanced cuts. In any fixed bit–trit splitting, [at least 25 of the 28 six-site marginals](problems/25-ame-8-6/separable-pairs.md) of a solution must be entangled between their bits and trits. A [normalized tensor](problems/25-ame-8-6/candidate.md) has 28 of 35 perfect complementary cut pairs. Any solution has [bit–trit Schmidt rank at least six](problems/25-ame-8-6/split_purity.md) in every local splitting and requires [at least 1,656 product-basis amplitudes](problems/25-ame-8-6/support.md), with at most 67/72 probability on any 1,296 of them. A different [explicit tensor](problems/25-ame-8-6/bell-exact.md) has purity below $1/800$ on all 70 reductions, with three complementary pairs perfect. A [five-symmetry tensor](problems/25-ame-8-6/five_near.md) has all 70 purities below $1/832$ and none equal to $1/1296$. [Dimension-reduction tests](problems/25-ame-8-6/seven-projection.md) exclude all local orthogonal projections of seven-level AME parents. Any solution has [at most five independent commuting projective product involutions](problems/25-ame-8-6/binary-symmetries.md); [three-site sign interactions](problems/25-ame-8-6/wedge-hadamard.md) cannot produce even one perfect balanced cut. A [rank-six ternary tensor](problems/25-ame-8-6/trit-candidate.md) improves the uniform purity bound to $1/852$ with all balanced ranks full. All [213 tested nine-party parents and three continuous families](problems/25-ame-8-6/nine_catalogue.md) fail under every single-site postselection. [Arbitrary pair fusion](problems/25-ame-8-6/nine_fusion.md) also fails for Kitamura’s parent and all three continuous families. An [unrestricted reconstruction criterion](problems/25-ame-8-6/marginal-compatibility.md) needs 35 five-site projectors and 21 six-site saturation tests. An [explicit pure six-site code](problems/25-ame-8-6/six-words.md) has dimension 27 of the required 36. Each six-site marginal has [trit rank at least 13](problems/25-ame-8-6/six_sector.md) in every bit–trit splitting. A [five-site marginal built from AME(4,6)](problems/25-ame-8-6/flag_extension.md) admits no AME purification. A [seven-party extension test](problems/25-ame-8-6/seed-extension.md) excludes the published seven-site seed. In every product basis the support satisfies [at most three independent ternary parity checks](problems/25-ame-8-6/ternary_bias.md). A [sparse construction test](problems/25-ame-8-6/sparse-fibres.md) excludes additive two-entry components. A [coherence bound](problems/25-ame-8-6/seed-diagonal.md) restricts every possible branch. [Research and verification](problems/25-ame-8-6/).

**Sources:** [Problem statement](https://lefttosolve.com/p/OpenQuantumProblem35.ame_8_6_open) · [Stabilizer and graph-state results](https://arxiv.org/abs/2603.18193v3).

<a id="m26"></a>

### 26. Rational 4×4 matrix multiplication in at most 47 products

**Question.** Can two arbitrary $4\times4$ matrices over $\mathbb Q$ be multiplied by a bilinear algorithm with at most 47 scalar products?

**Scope and resolution.** The required identity is $AB=\sum_{r=1}^{47}\gamma_r\alpha_r(A)\beta_r(B)$ for all rational $A,B$, with rational linear forms $\alpha_r,\beta_r$ and rational output matrices $\gamma_r$. Zero terms are allowed. A construction can be certified by matching all 4096 tensor coefficients. A lower bound must exclude every such rational decomposition.

**Sources:** [Problem statement](https://lefttosolve.com/p/aist-rank-4x4-matrix-multiplication-char0) · [48-product baseline](https://arxiv.org/abs/2506.13242).

**Partial result.** Every sum of up to ten terms of either verified 48-product scheme has tensor rank equal to its term count. A 47-product scheme can retain at most 37 complete summands from either seed. [Ten-term proof and verifier](problems/26-rational-matrix-multiplication/ten-local.md) · [Twelve-slot core obstruction](problems/26-rational-matrix-multiplication/core-local.md) A 47-product scheme can retain at most 42 of the published input-product lines even if every output matrix changes. [Pair-space proof and deformation tests](problems/26-rational-matrix-multiplication/deformation/) · [Six-slot exchange census](problems/26-rational-matrix-multiplication/deformation/cross-slots.md) · [Rectangular embeddings and sharp regrouping counts](problems/26-rational-matrix-multiplication/restriction/regroup.md) The unrestricted 47-product question remains open. [Proof, exact checks, and search records](problems/26-rational-matrix-multiplication/) · [All-input normalization and width-eight census](problems/26-rational-matrix-multiplication/width-eight/) · [Transformed dictionaries through width eleven](problems/26-rational-matrix-multiplication/width-eight/gauges.md) · [Mixed paired products and rank-one span](problems/26-rational-matrix-multiplication/deformation/mixed-pools.md) · [Five outside products](problems/26-rational-matrix-multiplication/deformation/slice-budget.md)

<a id="m27"></a>

### 27. Alon–Jaeger–Tarsi nowhere-zero vector conjecture

**Question.** For every finite field $F$ with $|F|\ge4$, every dimension $n$ and every invertible $A\in F^{n\times n}$, is there a vector $x\in(F^\times)^n$ such that $Ax\in(F^\times)^n$?

**Scope and resolution.** A counterexample must exhibit an invertible matrix for which every vector with nonzero coordinates has a zero coordinate in its image. A positive answer must cover arbitrary dimensions over every field in the stated range.

**Sources:** [Problem statement](https://lefttosolve.com/p/opg-a-nowhere-zero-point-in-a-linear-mapping) · [Finite-field results](https://arxiv.org/abs/2604.26320) · [August 2026 preprint](https://www.preprints.org/manuscript/202608.1194).

**Partial results.** [Cubic conditions and nowhere-zero vectors in dimension twenty-five](problems/27-alon-jaeger-tarsi/cubic.pdf) proves affine avoidance over F₅ through dimension 25. The proof uses a cubic identity on the shifts of a three-dimensional code. Lean 4 verifies five numerical certificates and steps in the derivative argument. [LaTeX](problems/27-alon-jaeger-tarsi/cubic.tex) · [Source and checks](problems/27-alon-jaeger-tarsi/cubic-arxiv.zip) · [Lean certificates](problems/27-alon-jaeger-tarsi/cubic/Verify.lean) · [Derivative equations](problems/27-alon-jaeger-tarsi/cubic/Equations.lean) · [Excess bound](problems/27-alon-jaeger-tarsi/cubic/Excess.lean) The first unresolved order here is 26.

[Incidences of short equations and nowhere-zero vectors in dimension twenty-four](problems/27-alon-jaeger-tarsi/incidence.pdf) proves affine avoidance through dimension 24 over F₅. The proof controls which short parity equations can occur together. Lean 4 recomputes all six integer bounds. [LaTeX](problems/27-alon-jaeger-tarsi/incidence.tex) · [Source and checks](problems/27-alon-jaeger-tarsi/incidence-arxiv.zip) · [Lean certificates](problems/27-alon-jaeger-tarsi/incidence/Verify.lean) · [Trace bound](problems/27-alon-jaeger-tarsi/incidence/TraceBound.lean)

[Exterior contraction and one extra form in the Alon–Jaeger–Tarsi problem](problems/27-alon-jaeger-tarsi/critical.pdf) extends homogeneous avoidance over F₅ with one extra form to rank 20. It also rules out blocking lists of 23 labels in rank 10 and 32 labels in rank 15 under the proper-subspace bound. [LaTeX](problems/27-alon-jaeger-tarsi/critical.tex) · [Source and checks](problems/27-alon-jaeger-tarsi/critical-arxiv.zip) · [Lean incidence bounds](problems/27-alon-jaeger-tarsi/critical/Blocks.lean) · [Lean arithmetic](problems/27-alon-jaeger-tarsi/critical/Arithmetic.lean)

[Residues on triangles and quartic forms in the Alon–Jaeger–Tarsi problem](problems/27-alon-jaeger-tarsi/residues.pdf) proves homogeneous avoidance with one extra form through rank 19 over F₅. The two auxiliary cover exclusions have rank 9 and length 21, and rank 14 and length 30. [LaTeX](problems/27-alon-jaeger-tarsi/residues.tex) · [Source and checks](problems/27-alon-jaeger-tarsi/residues-arxiv.zip) · [Lean arithmetic](problems/27-alon-jaeger-tarsi/residues/Arithmetic.lean)

[Pivots, parity checks and nowhere-zero vectors over the five-element field](problems/27-alon-jaeger-tarsi/pivots.pdf) proves affine avoidance over F₅ through dimension 23 and homogeneous avoidance with one extra form through rank 18. [LaTeX](problems/27-alon-jaeger-tarsi/pivots.tex) · [Source and checks](problems/27-alon-jaeger-tarsi/pivots-arxiv.zip) · [Lean arithmetic](problems/27-alon-jaeger-tarsi/pivots/Profiles.lean) · [Lean affine equivalence](problems/27-alon-jaeger-tarsi/pivots/Acceptance.lean)

[Affine fibres and nowhere-zero vectors over the five-element field](problems/27-alon-jaeger-tarsi/fibres.pdf) proves affine avoidance at five through dimension 22. [LaTeX](problems/27-alon-jaeger-tarsi/fibres.tex) · [Source and checks](problems/27-alon-jaeger-tarsi/fibres-arxiv.zip) · [Lean arithmetic](problems/27-alon-jaeger-tarsi/fibres/Profiles.lean)

[Collisions in projections and nowhere-zero vectors in dimension twenty-one](problems/27-alon-jaeger-tarsi/collisions.pdf) proves the affine result through dimension 21 over F₅. [LaTeX](problems/27-alon-jaeger-tarsi/collisions.tex) · [Source and checks](problems/27-alon-jaeger-tarsi/collisions-arxiv.zip) · [Lean arithmetic](problems/27-alon-jaeger-tarsi/collisions/Profiles.lean)

[Projections and nowhere-zero vectors over the five-element field](problems/27-alon-jaeger-tarsi/projections.pdf) proves affine avoidance through dimension 20 over F₅ and homogeneous avoidance with one extra form through rank 17. [LaTeX](problems/27-alon-jaeger-tarsi/projections.tex) · [Source and checks](problems/27-alon-jaeger-tarsi/projections-arxiv.zip) · [Lean arithmetic](problems/27-alon-jaeger-tarsi/projections/Profiles.lean)

[Nowhere-zero vectors over the seven-element field](problems/27-alon-jaeger-tarsi/seven.pdf) proves affine avoidance in every dimension over all eligible fields other than five. At primes at least seven it permits two extra excluded hyperplanes. [Source package](problems/27-alon-jaeger-tarsi/seven-arxiv.zip) · [Lean 4 proof](problems/27-alon-jaeger-tarsi/formal/Sharp/Field.lean) · [Irredundant coset covers and the Alon–Jaeger–Tarsi problem](problems/27-alon-jaeger-tarsi/generic.pdf) proves the logarithmic bounds of Pyber and Szegedy for finite abelian groups. [Source package](problems/27-alon-jaeger-tarsi/generic-arxiv.zip) · [Lean 4 proof](problems/27-alon-jaeger-tarsi/formal/Sharp/Group.lean) · [Earlier matrix constructions at 19, 23, 29 and 31](problems/27-alon-jaeger-tarsi/matrix-weights.pdf)

**Earlier results.** [Existence holds through dimension seventeen over every eligible field](problems/27-alon-jaeger-tarsi/nowhere-zero.pdf). That paper proves the one-extra-form theorem over F₅ through rank fifteen. [Source and certificates](problems/27-alon-jaeger-tarsi/nowhere-zero-arxiv.zip) · [The second preprint](problems/27-alon-jaeger-tarsi/supports.pdf) forces at least 155,004 two-dimensional subcodes on at most fifteen positions and 4,416 three-dimensional subcodes on at most seventeen in any order-eighteen failure over F₅. [Source package](problems/27-alon-jaeger-tarsi/supports-arxiv.zip) · [Cyclic flats and nowhere-zero vectors in positive characteristic](problems/27-alon-jaeger-tarsi/cyclic.pdf) gives affine avoidance in all dimensions for cyclic width at most two and for fundamental transversal matroids. [Source package](problems/27-alon-jaeger-tarsi/cyclic-arxiv.zip) · [Verification scope](problems/27-alon-jaeger-tarsi/verification.md)

<a id="m28"></a>

### 28. Catch-Up optimal draw

**Question.** For every positive integer $N$ with even $N(N+1)/2$, does optimal play in Catch-Up on $\{1,\ldots,N\}$ end in a draw?

**Scope and resolution.** Both scores start at zero. The first player takes exactly one integer and adds it to their score. On each later turn the player takes at least one remaining integer, scoring each in turn until reaching or exceeding the opponent’s score or exhausting the set. The higher final score wins. A proof must give both players a way to avoid a loss. A counterexample requires an admissible $N$ with a certified non-draw minimax outcome.

**Sources:** [Problem statement](https://lefttosolve.com/p/CatchUp.value_of_even_mul_succ_self_div_two) · [Computational reference](https://github.com/Kuberwastaken/c5-k4/blob/main/README.md).

<a id="m29"></a>

### 29. Minimum modulus for unique multiset sums

**Question.** Let $n\ge2$ and let $a_1,\ldots,a_n$ be distinct residues modulo a positive integer $N$. Suppose the only nonnegative integer vector satisfying $\sum_i k_i=n$ and $\sum_i k_i a_i\equiv\sum_i a_i\pmod N$ is $(1,\ldots,1)$. Must $N\ge2^n-2^{\lfloor\log_2 n\rfloor}$?

**Scope and resolution.** Fonollosa’s Conjecture 1 ranges over all sets of residues in a cyclic group. A counterexample requires a set below the bound with uniqueness among all multisets of size $n$, including those with repeated elements.

**Verified prior resolution.** Yes. [Robert Renneson’s Theorems 1.1 and 1.2](https://hexagonmath.org/pdf/2612.01482v1#page=1) give the exact minimum. Below $2^n$ every admissible modulus is $2^n-2^j$ for an integer $j\ge0$ with $2^j\le n$. The largest possible deficit is therefore $2^{\lfloor\log_2 n\rfloor}$. The [verification record](problems/29-minimum-modulus/) compares the full cyclic theorem with Fonollosa’s fixed binary construction and Inal’s separate minimum over finite abelian groups. The [full Lean replay](https://github.com/nazeeh111/open-mathematics/actions/runs/49807719532) passed for the release and all three local statements.

**Sources:** [Fonollosa, Conjecture 1](https://arxiv.org/abs/2607.08366) · [Reference computations](https://github.com/jarfo/min-modulus) · [Problem statement](https://lefttosolve.com/p/Arxiv.2607.08366.min_modulus).

<a id="m30"></a>

### 30. Latin-square imbalance at orders 1 modulo 3

**Question.** For every $n\ge1$ with $n\equiv1\pmod3$, is there a Latin square $L$ of order $n$ with imbalance $I(L)=4n(n-1)/9$?

**Scope and resolution.** On the symbols $0,\ldots,n-1$, let $p(r,s)$ be the column of symbol $s$ in row $r$. Set $D(r,t)=\sum_s\lvert p(r,s)-p(t,s)\rvert$ and $I(L)=\sum_{r<t}\lvert D(r,t)-n(n+1)/3\rvert$, using ordinary column distances and exact fractions. The question is attainment of the lower bound among all Latin squares. A refutation must exclude attainment for an admissible order.

**Status on 20 December 2026.** The unrestricted problem is open. The investigation is paused. Equality is equivalent to every distance being $a$ or $a+2$, where $a=(n(n+1)-2)/3$. Each row then has $(n-1)/3$ partners at the upper value. The [30 certified examples](problems/30-latin-square-imbalance/lean/Witnesses.lean) include order 1, every eligible order through 85 and order 97. Order 88 is the first gap. Xia, Gomes, Selman and Szeider gave examples through 52. The remaining certificate history is credited to [Trlstanc and contributors, retiredrats and Abdul-Hadi](problems/30-latin-square-imbalance/#prior-work-and-credit).

[Row symmetry and transversal extensions of Latin squares with small imbalance](problems/30-latin-square-imbalance/symmetries/symmetries.pdf) proves that after one symbol is omitted without renumbering, at most four rows of an attaining square can have transitive remaining distances. Extending any group position table along one transversal fails for every eligible order above one. At order 88 this class has $I\ge8800$, compared with the target $10208/3$. The paper also rules out one-position repairs of four specific order-109 examples. Neither exclusion covers all Latin squares. [Source and certificates](problems/30-latin-square-imbalance/symmetries/symmetries-arxiv.zip) · [Checks and Lean scope](problems/30-latin-square-imbalance/symmetries/)

**Earlier work.** [Latin squares of small imbalance](problems/30-latin-square-imbalance/imbalance.pdf) gives $M(n)=O_\varepsilon(n^{73/29+\varepsilon})$ for every $\varepsilon>0$ in all orders and $M(n)\le(1/(2\pi^2)+o(1))n^2\log^2 n$ for $n+1$ prime, where $M(n)=\min_L I(L)$. The latter constant is sharp among leave-one-out Williams designs even with independent shifts, multipliers, inversions and reversals per symbol. For odd primes $p=n+1\equiv2\bmod 3$, this family attains the bound exactly at $p=5,11$. With a common exponent the Latin property forces a common shift for every prime $p\ge7$. For a common shift with rank movements at most one, attainment at large primes would force the mean displacement to have variation at least $p^{1/3-o(1)}$ in residue order. Multiplication of units up to sign, even with independent invertible powers, fails at every eligible order above four by a sharp cubic bound. For arbitrary Latin squares at distinct nearby orders, the paper gives a lower bound on changes of matched ranks. Extending any square of imbalance $o(n^3)$ along $o(\sqrt n)$ disjoint transversals forces imbalance at least $(1/12-o(1))n^3$. At order 82 a three-rank change gives $I=2952$. With the earlier [certificates through 79](https://github.com/Trlstanc/latin-square-imbalance/tree/feb33ce1b9bba6efacb62debac062a2a5db1e19d) and [order 85](https://github.com/lefttosolve2/open-math-agents/pull/165795), this covers every eligible order through 85. Orders n ≤ 52 were covered earlier by arXiv:2603.08322, Theorem 6. A separate certificate at order 97 gives $I=12416/3$. At order 82 the same distances occur in $27{,}487{,}816{,}992$ pairwise nonisotopic examples outside all group tables. The [Lean proofs and replay instructions](problems/30-latin-square-imbalance/#lean-coverage) cover equality, the finite range, a prime-family bound and structural restrictions. The first remaining order is 88. Lean proves an excess of at least 228 there under a common shift and at most one place of movement per rank, with independent multipliers, inversions and reversals. This leaves unrestricted Latin squares open.

**Prescribing distances in one square.** For each sufficiently large $n$ and any even $d$ within $n$ of $n(n+1)/3$, [Prescribing distances on almost all row pairs of a Latin square](problems/30-latin-square-imbalance/intervals/near/near.pdf) constructs a square with $D=d$ on all but $O(n(\log n)^C)$ unordered pairs. One can also prescribe the endpoint pattern of a particular regular graph with that many exceptions. The small distances inside bundles prevent attainment.

[Prescribed row distances and column intervals in Latin squares](problems/30-latin-square-imbalance/intervals/intervals.pdf) gives a single cyclic square at every sufficiently large eligible order with either chosen endpoint on all but $O(n^{8/9}(\log n)^{4/3})$ nonzero shifts. For $q=9^d$ with large $d$ and $n=(q+2)(q^2-1)$ a different construction realizes the upper endpoint outside $O(n^{2/3}\log n)$ nonzero shifts. Its antipode fails the equality test. Another construction allows independent endpoint choices on $n/3-O(1)$ shifts up to sign. For all sufficiently large eligible orders, every admissible cyclic endpoint pattern occurs as an exact average of any $q\ge(\log n)^{45}$ cyclic squares. This advances the averaging question of list length. It leaves open realization in one square. The [proofs, tests and formal coverage](problems/30-latin-square-imbalance/intervals/) distinguish the paper theorems from Lean-checked steps.

**Independent prescriptions.** For every fixed $\varepsilon>0$ and all sufficiently large $n$, fix at least $(1-\varepsilon)n/2$ shifts up to sign. The set is chosen by the construction. At each selected shift specify any even target within $c_\varepsilon n$ of the mean. [Theorem 1.1](problems/30-latin-square-imbalance/independent/independent.pdf) realizes all the choices in one cyclic square. The exceptional shift $b$ still has distance far below the mean. [Source, tests and partial Lean coverage](problems/30-latin-square-imbalance/independent/)

**All row pairs with a growing tolerance.** [Row distances in Latin squares after deleting rows and symbols](problems/30-latin-square-imbalance/deletions/deletions.pdf) gives a square at every order $n\ge2$ with maximum error $O(n^{101/80}\sqrt{\log n})$. Deleting one row and symbol from an order-$(n+1)$ perfectly balanced table and restoring both Latin conditions with root mean square movement $o(\sqrt n)$ ranks forces total imbalance at least $(\pi/36-o(1))n^3$ and maximum error at least $(2/3-o(1))n$. For $2n+3$ prime, a repair of the folded multiplication table meets both asymptotic bounds simultaneously. The displacement assumption leaves unrestricted attainment open. [Source, tests and partial Lean coverage](problems/30-latin-square-imbalance/deletions/)

**Sublinear error on every pair.** For $n=p-1$ and $p$ a sufficiently large prime, [Uniform row distances in Latin squares of prime-minus-one order](problems/30-latin-square-imbalance/smoothing/smoothing.pdf) gives one cyclic square with maximum error $O_\varepsilon(n(\log\log n)(\log\log\log n)/\log n)$ and $I\le n^{2+\varepsilon}$. For every fixed $\varepsilon>0$ this applies to infinitely many eligible orders. Theorem 7.1 gives a lower bound for edits of the shifted Williams table and excludes attainment by this construction at sufficiently large orders. The unrestricted question remains open. [Source, tests and partial Lean coverage](problems/30-latin-square-imbalance/smoothing/)

**Improved maximum error.** [Approximate Dirichlet inversion and distances in Latin squares](problems/30-latin-square-imbalance/rational/rational.pdf) proves that at $n=p-1$ with $p$ prime, one square has maximum error at most $n\exp(-\log n/(\log\log n)^C)$ and total imbalance at most $n^{2+o(1)}$. Theorem 1.2 allows independent changes at a sparse set of ratios while controlling every other pair. A lower bound for changes on arithmetic progressions shows that the squares used for the maximum estimate still have error at least $p^{1-o(1)}$ at some pair and $I(L)\gg p^2\log^2 p$. The hypothesis on the changes is essential. [Source and tests](problems/30-latin-square-imbalance/rational/) · [Partial Lean audit](problems/30-latin-square-imbalance/rational/lean/RationalCheck.lean)

[Nearly linear maximum distance error in Latin squares](problems/30-latin-square-imbalance/kernels/) gives a square at every order with every distance within $Cn(\log(2n))^C$ of the mean, using the Riemann hypothesis for Dirichlet $L$-functions. An earlier prime interval estimate gives $O_\varepsilon(n^{16/15+\varepsilon})$. The result controls the maximum separately from the total bounds below. Exact attainment remains open.

[Simultaneous bounds on imbalance and row distances](problems/30-latin-square-imbalance/joint/) gives one square at every order with total imbalance at most $n^{5/2}$ and largest error at most $n^{3/2}$, up to logarithmic factors. Another choice gives $n^{11/4}$ and $n^{5/4}$ respectively. These exponents use the Riemann hypothesis for Dirichlet $L$-functions. The paper also gives a version using an older prime interval estimate. Exact attainment remains open.

[Four rows in Latin squares of minimum imbalance](problems/30-latin-square-imbalance/quartets/) shows that in any attaining square of even eligible order at least 64, two four-row sets that split every symbol evenly between the two halves of the columns share at most one row. In abelian translation squares each such set must be a coset of order four. Existence of such sets is not assumed in the original question.

**New families of orders.** [Row distances in Latin squares and equidistant sets on a torus](problems/30-latin-square-imbalance/phases/phases.pdf) gives maximum error $O(n)$ at all orders $(3p-1)/2$ with $p$ an odd prime, and $O((1+s)n)$ at $3(p-1)/2+s$ for $0\le s\le\log p/(10\log\log p)$ and $p$ sufficiently large. A second construction uses finite subgroups of a torus. Theorem 4.1 gives the sharp asymptotic ratio $\pi^2/3$ for equidistant sets at the specified separation. Prefix counts force cubic imbalance in both constructions with fixed parameters. Theorem 8.1 separates maximum error from total error by an exchange in two rows. Exact attainment remains open. [Sources, tests and credits](problems/30-latin-square-imbalance/phases/) · [Partial Lean audit](problems/30-latin-square-imbalance/phases/lean/PhaseCheck.lean)

**Changing the first column.** At eligible orders $n\ge7$, no three consecutive column rotations of a Latin square all attain. [The Lean theorem](problems/30-latin-square-imbalance/rotations/lean/SmallOrders.lean) allows arbitrary Latin squares. The [paper](problems/30-latin-square-imbalance/rotations/rotations.pdf) shows that the number of attaining rotations is at most $n/2+(\pi/\sqrt6+o(1))\sqrt n$. For position tables $P(i,s)=p(i+s)$ over finite abelian groups this improves to $o(n)$ and to $O(n^{4/5})$ for prime orders. A single attaining rotation remains possible under these restrictions. [Source, checks and coverage](problems/30-latin-square-imbalance/rotations/)

**Four folded blocks.** For prime $p=2m+1$, form a Latin position table of order $2m$ from four folded multiplication tables with any split of ranks, independent unit powers and multipliers, and either orientation per block. For any fixed prime $r$ dividing $m$, the [paper](problems/30-latin-square-imbalance/halves/halves.pdf) proves $I\gg_{r,\varepsilon}p^{11/4-\varepsilon}$ for large $p$. At order 88 a separate grid calculation gives $I\ge23408/3$ in this family. [Lean checks](problems/30-latin-square-imbalance/halves/lean/) cover the certificate inequalities and the final deduction from the row hypothesis. The [enumeration](problems/30-latin-square-imbalance/halves/checks/order88.cpp) is external to Lean. The unrestricted question at order 88 remains open. [Source and coverage](problems/30-latin-square-imbalance/halves/)

**Sources:** [Source paper](https://arxiv.org/abs/2603.08322) · [Problem statement](https://lefttosolve.com/p/aist-latin-square-imbalance-1-mod-3.R1.H2).

<a id="m31"></a>

### 31. The real 6×3 Goreinov–Tyrtyshnikov–Zamarashkin problem

**Question.** For every $U\in\mathbb R^{6\times3}$ satisfying $U^{\mathsf T}U=I_3$, do some three rows $I$ give $6U_I^{\mathsf T}U_I-I_3\succeq0$?

**Scope and resolution.** Here $U_I$ is the submatrix of the selected rows. The assertion includes frames with six distinct nonzero row directions. A counterexample must have exactly orthonormal columns and fail the positive semidefinite test for all twenty triples.

**Result.** The [preprint](problems/31-real-gtz/paper.pdf) and [Lean theorem](problems/31-real-gtz/lean/GTZ/Theorem.lean) give the sharp bound $1/6$ for the least Gram eigenvalue and classify the four equality cases. Every nonsingular triple on an equality frame is sharp. Six distinct nonzero directions give strict inequality. The [finite certificate](problems/31-real-gtz/certificate/) and [axiom audit](problems/31-real-gtz/lean/Audit.lean) cover this real dimension pair only.

**Sources:** [Real-frame reference](https://arxiv.org/html/2611.34506v1) · [Open Problems in Numerical Linear Algebra, RA-18](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/randomized-and-low-rank-approximation/RA-18/README.md).

<a id="m32"></a>

### 32. Morley tetrahedra with four equal cross edges

**Question.** If the Morley tetrahedron obtained by trisecting the six dihedral angles of a nondegenerate tetrahedron $ABCD$ is regular, must some relabeling satisfy $AC=AD=BC=BD$?

**Scope and resolution.** Conjecture 8.1 uses the source’s trisection construction. A counterexample must establish nondegeneracy and regularity of that construction and exclude the four equal cross edges for every relabeling.

**Sources:** [Source paper, Conjecture 8.1](https://arxiv.org/html/2609.06553v3) · [Problem statement](https://lefttosolve.com/p/arxiv-2609.06553).

<a id="m33"></a>

### 33. Four-color bound for 2-homogeneous cubic graphs

**Question.** Does every finite simple cubic graph that admits a proper 2-homogeneous vertex coloring admit one using at most four colors?

**Scope and resolution.** Each vertex has degree three, adjacent vertices have distinct colors, and exactly two colors occur in each open neighborhood. A counterexample must admit a coloring satisfying these conditions and exclude every such coloring with at most four colors.

**Sources:** [Lužar–Soták, Problem 5.1](https://arxiv.org/html/2511.02892v1) · [Bipartite and claw-free cases](https://arxiv.org/abs/2611.16649).

<a id="m34"></a>

### 34. Vertex deletion and 1-isolation in triangle-free cubic graphs

**Question.** For a connected finite simple triangle-free cubic graph $G$ with $\iota_1(G)=|V(G)|/4$, must $\iota_1(G-v)=\iota_1(G)-1$ for every vertex $v$?

**Scope and resolution.** Here $\iota_1(H)$ is the minimum size of a vertex set $S$ for which the subgraph induced outside its closed neighborhood $N[S]$ has maximum degree at most one. Deletion gives the induced graph on the remaining vertices. A counterexample must establish the equality hypothesis for $G$ and a failure at a specified vertex.

**Source:** [Büyükçolak–Yetgin, Problem 19](https://arxiv.org/html/2611.39474v1).

<a id="m35"></a>

### 35. Broom maximizers in ornamentation lattices

**Question.** For every $n\ge1$, does some rooted broom maximize $M(T)$ over all rooted trees $T$ on $n$ vertices, where $M(T)$ counts the chains of maximum length in the ornamentation lattice of $T$?

**Scope and resolution.** A broom is a path rooted at one endpoint with leaves attached at the other, including the path and star cases. A tie with another tree is permitted. A refutation requires a tree with strictly more maximum-length chains than every broom of its order. Corollary 4.7 gives the source’s linear-extension formulation.

**Source:** [Bach–Cho–Lu–Todorovic, Question 8.3](https://arxiv.org/html/2611.39188v1).

<a id="m36"></a>

### 36. Nice gluing for four-generator numerical semigroups

**Question.** Let $S$ be a numerical semigroup with exactly four minimal generators. Over the source’s coefficient field $K$, suppose its monomial curve and tangent cone are both complete intersections. Must $S$ admit a nice gluing of two numerical semigroups whose monomial curves both have complete-intersection tangent cones?

**Scope and resolution.** Nice gluing uses Jafari–Zarzuela’s Definition 3.1, including its generator exclusions, which are interchanged in Definition 2.1 of the question paper. The target imposes no extra characteristic restriction. A counterexample must satisfy both complete-intersection hypotheses and exclude all possible gluing partitions in both orientations.

**Sources:** [Arslan–İnce, Question 2.11](https://arxiv.org/html/2611.40032v1) · [Jafari–Zarzuela, Definition 3.1](https://arxiv.org/pdf/1303.3789).

<a id="m37"></a>

### 37. Even-cycle decompositions of triangle-free 4-regular graphs

**Question.** Is there a finite simple triangle-free, 3-vertex-connected, 4-regular graph whose edge set cannot be partitioned into simple even cycles?

**Scope and resolution.** An example must meet all four graph restrictions and exclude every even-cycle decomposition, with no bound on the number of cycles. A negative answer must give a decomposition or prove its existence for every graph satisfying the hypotheses.

**Source:** [Diko–Mazák, Question 4 (Markström)](https://arxiv.org/html/2611.41240v1#S7).

**Open. Investigation paused after the December 2026 consolidation.**

**[Prescribed pairings and four-edge cuts](problems/37-even-cycle-decompositions/transitions/)**. A counterexample exists if and only if one exists under the weaker condition that a single vertex meets every triangle, with simplicity, 3-vertex-connectivity and degree four retained. The proof constructs a triangle-free graph from two copies of a vertex deletion. Under a packing bound, a smallest counterexample would also have at least half its vertices rounded down on the even side of every nontrivial four-edge cut. The paper gives sufficient conditions for joining two odd-order graphs and for trees of pieces. The [376-vertex example](problems/37-even-cycle-decompositions/transitions/checks/cycles.json) has 135 simple even cycles covering all 752 edges once. Lean verifies parts of the proof. [Paper](problems/37-even-cycle-decompositions/transitions/paper.pdf) · [LaTeX and ancillary files](problems/37-even-cycle-decompositions/transitions/arxiv.tar.gz) · [Verification and credit](problems/37-even-cycle-decompositions/transitions/checks/record.md) · [Lean coverage](problems/37-even-cycle-decompositions/transitions/lean/) · [Remaining cases](problems/37-even-cycle-decompositions/transitions/README.md#remaining-cases)

**Order bound.** The [order theorem](problems/37-even-cycle-decompositions/separators/paper.pdf) excludes counterexamples through order 30, extending the [earlier bound of 26](problems/37-even-cycle-decompositions/paper.pdf) and the bound of 20 in Diko–Mazák. The proof allows 4-edge-connectivity in place of 3-vertex-connectivity. Under the original assumptions it also gives a partition into balanced simple cycles for every even binary weighting through order 28.

A counterexample has at least 31 vertices. Its number of proper four-colourings is divisible by 72, and deleting any induced cycle cannot leave a connected bipartite graph. The proofs do not cover all large atoms or their expansions. [Proof and gap](problems/37-even-cycle-decompositions/separators/) · [LaTeX and ancillary programs](problems/37-even-cycle-decompositions/separators/arxiv.tar.gz) · [Replay and credit](problems/37-even-cycle-decompositions/separators/checks/record.md) · [Formal coverage](problems/37-even-cycle-decompositions/separators/lean/)

**An additional necessary condition.** No counterexample can split into an induced 2-vertex-connected bipartite graph and an induced connected unicyclic graph. The [proof](problems/37-even-cycle-decompositions/unicycle/paper.pdf) uses a parity argument on rooted trees and bonds and allows triangles. [Source bundle](problems/37-even-cycle-decompositions/unicycle/arxiv.tar.gz) · [Examples and checks](problems/37-even-cycle-decompositions/unicycle/checks/record.md) · [Lean coverage](problems/37-even-cycle-decompositions/unicycle/lean/)

**Cycle removal.** In a counterexample we could delete an even cycle, then suppress degree-two vertices to get a smaller loopless 4-edge-connected quartic multigraph with no four-clique. With weights given by the path lengths modulo two, at most one parallel class has both weights. The smaller graph would have no balanced cycle partition. This condition does not characterize counterexamples. For each prime p at least 13 there is a decomposable graph of order 10p+11 with two shortest even cycles, one extending to a partition and one leaving an obstruction. [Paper](problems/37-even-cycle-decompositions/removal/paper.pdf) · [Source bundle](problems/37-even-cycle-decompositions/removal/arxiv.tar.gz) · [141-vertex example](problems/37-even-cycle-decompositions/removal/checks/prime13.json) · [Verification and credit](problems/37-even-cycle-decompositions/removal/checks/record.md) · [Lean coverage](problems/37-even-cycle-decompositions/removal/lean/)

**Girth at least 16.** Every simple quartic graph of girth at least 16 with all cuts separating two cycles of size at least eight has a partition into simple even cycles. Under that cut bound, only odd orders and girths 5 through 15 remain possible for a counterexample. The theorem also allows smaller cuts subject to a bound on disjoint shores. A graph on 297,651 vertices with a separating triple admits 11,025 simple even cycles covering every edge exactly once. [Paper](problems/37-even-cycle-decompositions/neighbourhoods/paper.pdf) · [Source bundle](problems/37-even-cycle-decompositions/neighbourhoods/arxiv.tar.gz) · [Example and checks](problems/37-even-cycle-decompositions/neighbourhoods/checks/) · [Verification and credit](problems/37-even-cycle-decompositions/neighbourhoods/checks/record.md) · [Lean coverage](problems/37-even-cycle-decompositions/neighbourhoods/lean/)

**Cuts separating two cycles.** In a finite simple triangle-free quartic graph let `l` denote the length of a shortest even cycle. If every cut separating two cycles has size at least `l + 4`, the edges split into two bipartite even-degree subgraphs and hence into simple even cycles. [Paper](problems/37-even-cycle-decompositions/boundary/paper.pdf) · [Source bundle](problems/37-even-cycle-decompositions/boundary/arxiv.tar.gz) · [Example](problems/37-even-cycle-decompositions/boundary/checks/graph33.json) · [Verification and credit](problems/37-even-cycle-decompositions/boundary/checks/record.md) · [Lean coverage](problems/37-even-cycle-decompositions/boundary/lean/)

**Through 90 under cut and parity hypotheses.** A simple triangle-free 3-vertex-connected quartic graph with no nontrivial four-edge cut and at most 90 vertices decomposes into simple even cycles if its order is even or some separating triple leaves an odd component. In that range the graphs requiring more than two bipartite even-degree layers are exactly the Petersen arrangements. The first even example has 86 vertices and a partition into 16 simple even cycles. [Paper](problems/37-even-cycle-decompositions/flows/paper.pdf) · [Source bundle](problems/37-even-cycle-decompositions/flows/arxiv.tar.gz) · [Example](problems/37-even-cycle-decompositions/flows/checks/witness/petersen-86.json) · [Verification and credit](problems/37-even-cycle-decompositions/flows/checks/record.md) · [Lean coverage](problems/37-even-cycle-decompositions/flows/lean/)

**Two bipartite layers.** For a counterexample of even order, pack disjoint sets with at least four vertices inside and four outside. Count a side of a four-edge cut twice. Count a connected set once if exactly three outside neighbours each receive two edges from it and there are no other leaving edges. Some packing must score at least six. In particular, a 4-vertex-connected counterexample of even order would need three disjoint sides of nontrivial four-edge cuts. The 100-vertex Petersen example has no split into two layers, yet it admits 26 simple even cycles partitioning its edges. [Paper](problems/37-even-cycle-decompositions/splits/paper.pdf) · [LaTeX and ancillary files](problems/37-even-cycle-decompositions/splits/arxiv.tar.gz) · [Example](problems/37-even-cycle-decompositions/splits/checks/witness/petersen.json) · [Verification and credit](problems/37-even-cycle-decompositions/splits/checks/record.md) · [Lean coverage](problems/37-even-cycle-decompositions/splits/lean/)

**Interpolation and three terminals.** Subdivide three marked edges in each of a collection of odd-order quartic pieces. Identify the resulting terminals in pairs according to a simple 3-edge-connected cubic graph. Two binary rank tests on each piece ensure a partition into balanced simple cycles for every binary weighting of even total. The examples have nonbipartite interiors of unbounded order. This gives a sufficient condition for Markström’s question. [Paper](problems/37-even-cycle-decompositions/routing/paper.pdf) · [LaTeX and ancillary files](problems/37-even-cycle-decompositions/routing/arxiv.tar.gz) · [Examples and verification](problems/37-even-cycle-decompositions/routing/checks/) · [Verification record](problems/37-even-cycle-decompositions/routing/checks/record.md) · [Lean coverage](problems/37-even-cycle-decompositions/routing/lean/)

**Small separators and balanced cycles.** Count the edges leaving a vertex set in pairs at each outside vertex, rounding up. For a counterexample of even order or girth at least 48, at least three disjoint sets must each have at most five outside neighbours and at most ten leaving edges, with four or more vertices on each side. The new paper also treats a family with arbitrarily many such sets. [Paper](problems/37-even-cycle-decompositions/distant/paper.pdf) · [Source bundle](problems/37-even-cycle-decompositions/distant/arxiv.tar.gz) · [Verification and credit](problems/37-even-cycle-decompositions/distant/checks/record.md) · [Lean coverage](problems/37-even-cycle-decompositions/distant/lean/)

<a id="m38"></a>

### 38. Rank-one 6×6 matrix recovery with 19 measurements

**Question.** Are there 19 real matrices $A_i\in\mathbb R^{6\times6}$ such that $X\mapsto(\operatorname{tr}(A_i^{\mathsf T}X))_{i=1}^{19}$ is injective on all real matrices of rank at most one, including zero?

**Scope and resolution.** Equivalently, is there a 17-dimensional real subspace of $\mathbb R^{6\times6}$ whose nonzero elements all have rank at least three? Differences of two matrices of rank at most one are exactly the matrices of rank at most two. A construction must exclude all such nonzero differences in the kernel. An impossibility proof must cover every real measurement family.

**Sources:** [Xu, §5](https://arxiv.org/abs/2506.17572v2) · [Low-rank recovery reference](https://arxiv.org/abs/1505.07204) · [Open Problems in Numerical Linear Algebra, RA-17](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/randomized-and-low-rank-approximation/RA-17).

**Verified prior resolution, 12 December 2026.** Yes. [Wenchang Yang and Yi Wang, Theorem 5.1](https://hexagonmath.org/pdf/2612.01101v1#page=20) gives $M(6,4)\ge17$ since $\Delta(6,4)=1764$ is even. Corank below four is rank at least three. The [explicit verification](problems/38-rank-one-recovery/) gives 19 real measurements and excludes every nonzero real common zero of the $3\times3$ minors in their kernel. This settles the stated case only. RA-17 asks for the minimum in all dimensions and ranks.

<a id="m39"></a>

### 39. Birch–Swinnerton-Dyer rank conjecture

**Question.** For every elliptic curve $E$ over $\mathbb Q$, does $\operatorname{ord}_{s=1}L(E,s)=\operatorname{rank}E(\mathbb Q)$?

**Scope and resolution.** The left side is the order of vanishing of the Hasse–Weil $L$-function at $s=1$. The right side is the rank of the Mordell–Weil group of rational points. Resolution requires equality in arbitrary rank or a curve with rigorously established unequal analytic and algebraic ranks. The target concerns the rank equality in the Clay statement.

**Sources:** [Clay’s official statement](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf) · [Gross’s lectures](https://people.math.harvard.edu/~gross/preprints/lectures-pcmi.pdf) · [Yun–Zhang on function fields](https://arxiv.org/abs/1712.08026).

<a id="m40"></a>

### 40. Shannon capacity of the seven-cycle

**Question.** How many messages per channel use can be distinguished with zero error when only neighboring symbols can be confused? On $C_7$ the symbols are residues modulo 7. Two are adjacent if their cyclic distance $\delta(x,y)=\min(|x-y|,7-|x-y|)$ is one, using representatives $0,\ldots,6$. Determine

```math
\Theta(C_7)=\sup_{d\ge1}\alpha(C_7^{\boxtimes d})^{1/d}.
```

Here $\alpha$ is the largest size of an independent set. In the strong power two distinct words are adjacent exactly when every coordinate has distance at most one.

**Bounds checked 20 December 2026.** [Itty, Rosin, Carstensen and Reichman, v2](https://arxiv.org/abs/2607.21517v2) give 134,753 words of length 10. [Buys, Polak and Zuiddam](https://arxiv.org/abs/2607.29681) and [Tandon](https://arxiv.org/abs/2608.30273) give stronger product constructions. [Lovász’s theta bound](https://doi.org/10.1109/TIT.1979.1055985) gives $\Theta(C_7)\le 7\cos(\pi/7)/(1+\cos(\pi/7))\approx3.3176672074$ across all powers.

**Partial result, investigation paused.** [Theorem 15.1](https://github.com/nazeeh111/open-mathematics/blob/80a9bf59750a694337c95bc579e6775626cd42fc/problems/40-shannon-capacity-c7/matching/main.pdf) of *Matching first and second marks in codes for the seven-cycle* proves
```math
3.258852129545237 < \Theta(C_7) \le \vartheta(C_7).
```

The construction extends Mira’s marked codes, uses Rethna Pulikkoonattu’s refinement of the products, and chooses one of four phases in each main copy. The [source bundle and data](https://github.com/nazeeh111/open-mathematics/blob/80a9bf59750a694337c95bc579e6775626cd42fc/problems/40-shannon-capacity-c7/matching/arxiv.tar.gz) give the finite dimension $d_{24}$ and $M_{24}=\lfloor 3.258852129545237^{d_{24}}\rfloor+1$. Different partial choices separate in a specified position that all continuations preserve. The proof checks $M_{24}^e>K^{d_{24}}$ against each earlier size $K$ at length $e$. The increase over [Pulikkoonattu’s second threshold](https://github.com/nazeeh111/open-mathematics/blob/80a9bf59750a694337c95bc579e6775626cd42fc/problems/40-shannon-capacity-c7/audit/pulikkoonattu.md) is $0.00000000376837137$. The [replay](https://github.com/nazeeh111/open-mathematics/blob/80a9bf59750a694337c95bc579e6775626cd42fc/problems/40-shannon-capacity-c7/README.md#replay-prior-work) includes the December 7 certificate of Zach Sparks and its successors.

The [integer checks](https://github.com/nazeeh111/open-mathematics/blob/80a9bf59750a694337c95bc579e6775626cd42fc/problems/40-shannon-capacity-c7/matching/README.md#four-phases) cover 39,837,111 alternatives, 88 balances and 800 gains. [Lean 4](https://github.com/nazeeh111/open-mathematics/blob/80a9bf59750a694337c95bc579e6775626cd42fc/problems/40-shannon-capacity-c7/lean/Matching.md#four-phases) verifies 915 arithmetic statements starting at the retained table. Deriving the physical choices and the required schedule count for this specific construction remains a written argument. [Section 16](https://github.com/nazeeh111/open-mathematics/blob/80a9bf59750a694337c95bc579e6775626cd42fc/problems/40-shannon-capacity-c7/matching/phasecost.tex) bounds the shared randomness needed to reproduce this particular distribution. It gives no converse for arbitrary codes. The [status note](https://github.com/nazeeh111/open-mathematics/blob/80a9bf59750a694337c95bc579e6775626cd42fc/problems/40-shannon-capacity-c7/PAUSED.md) records the remaining gap and review limits.

**Earlier finite result.** The [length-700 construction](problems/40-shannon-capacity-c7/) gives
```math
3.258840828519472217045278549235 < M^{1/700} \le \Theta(C_7).
```
Here $M$ is the [exact count](problems/40-shannon-capacity-c7/data/verified.json). The [paper](problems/40-shannon-capacity-c7/paper/main.pdf) uses conditional point exchanges and cuts on partially conflicting products. Replacing 43 individual occurrences in the 175-coordinate column by ordinary parity classes contributes more than $3.21\cdot 10^{-8}$ in rate. Two further codes of lengths 15 and 20 improve the total when used at 112 selected occurrences. The [source archive](problems/40-shannon-capacity-c7/paper/arxiv.tar.gz) includes the certificate. A cyclic-neighborhood checker and an [independent cube-packing check](problems/40-shannon-capacity-c7/audit/cubes.py) cover the implicit words. Both give $M^{700}>K^{700}$ against [Casey-allard's cycle 23](https://github.com/Casey-allard/shannon/blob/e119eb3324cfb3046fa80fefa8bd13fee2d718dd/research/stage26_theta_c7/primal/cycle23_recovery/joint_physical_c23.json), with $K^{1/700}$ between $3.258840754746108517194270523056$ and $3.258840754746108517194270523057$.

The [intermediate Lean 4 proof](problems/40-shannon-capacity-c7/lean/Checkpoint.lean) establishes a strict lower bound of $3.258840779684074841572139967079$. Its [build instructions](problems/40-shannon-capacity-c7/lean/) distinguish the stronger numerical target and the separate all-powers proof.

The [thirteen exact replays](problems/40-shannon-capacity-c7/data/replays.json) include [Sparks X002](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/tree/1445683bc145445cfd1bcb7753782479565e2a9e/updates/2026-12-07), [Ahmed](https://github.com/mustafa-sec/shannon-capacity-c7/tree/312ee77f931dfef8236a60d63e6828c9f71e71d8), and Casey-allard's cycles 19 through 23. The [later Sparks proof](https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/blob/708730d9ba17032513c8e515c315d2201c7fe967/updates/2026-12-07/FORMAL_VERIFICATION.md) concerns the same Dec 7 numerical witness.

**Upper-bound method.** The [Schatten projection bounds](problems/40-shannon-capacity-c7/trace-bound/main.pdf) satisfy $\mathcal O_p(C_7^{\boxtimes d})=(7/2)^d$ for all $p>0$ and $d\ge1$. They therefore cannot improve the Lovász ceiling. [Source archive](problems/40-shannon-capacity-c7/trace-bound/arxiv.tar.gz).

**Inertia bounds.** The [translation-invariant inertia theorem](problems/40-shannon-capacity-c7/inertia/main.pdf) determines the exponential rate of the best Cvetković bound with arbitrary Hermitian weights depending on the difference vector. That rate is $5$. The proof uses a general entropy formula and [nine exact degree-ten identities](problems/40-shannon-capacity-c7/inertia/). The restriction to translation-invariant weights is essential. [Source archive](problems/40-shannon-capacity-c7/inertia/arxiv.tar.gz).

**Tensor powers.** The [geometric rank theorem](problems/40-shannon-capacity-c7/tensor/main.pdf) applies to any tensor whose powers restrict to nonsingular diagonals on all constant-composition codes. Optimizing separately on successive powers gives the regularized Haemers minrank rate, $7/2$ on the seven-cycle. Restricting powers of one fixed admissible matrix to the largest composition classes gives optimum $7/2^{6/7}$. [Source archive](problems/40-shannon-capacity-c7/tensor/arxiv.tar.gz).

**Autocorrelations.** [Translated autocorrelations of codes on odd cycles](problems/40-shannon-capacity-c7/autocorrelation/main.pdf) proves that even arbitrary signed kernels, optimized at each power under the stated normalization and translation tests, yield Lovász's bound in exponential rate. For $C_7$ each individual real upper estimate is strictly smaller than $\vartheta(C_7)^n$ before rounding. [LaTeX archive](problems/40-shannon-capacity-c7/autocorrelation/arxiv.tar.gz).

**Fourth power.** The [rank rigidity theorem](problems/40-shannon-capacity-c7/rigidity/main.pdf) confines the Haemers minrank of $C_7^{\boxtimes 4}$ to $[175,189]$ over every field. This sharpens the iterated rank lower estimate of $172$. The fourth minrank and the capacity are both undetermined. [Source archive with the covering check](problems/40-shannon-capacity-c7/rigidity/arxiv.tar.gz).

**Remaining question.** For a new code of size $L$ in $j$ coordinates, the comparison with Theorem 15.1 is $L^{d_{24}}>M_{24}^j$. The width of the interval up to Lovász’s bound is less than $0.058815077848858392733208298072381372$. An improved ceiling must hold across all powers.

<a id="m41"></a>

### 41. Length-333 Legendre pairs

**Question.** Do two sign sequences $a,b\in\{-1,1\}^{333}$ exist with $\sum_i a_i=\sum_i b_i=1$ and

```math
\sum_{i=0}^{332}(a_i a_{i+s}+b_i b_{i+s})=-2
\qquad (s=1,\ldots,332),
```

where indices wrap modulo 333? These are periodic correlations. [Entry 10](#m10) concerns aperiodic Golay pairs. A Legendre pair would give a structured Hadamard matrix of order 668. The [order-668 constructions discussed on pp. 19–20](https://hexagonmath.org/pdf/2611.00637v1#page=20) use different arrays and do not supply this pair.

**Exclusions checked 11 December 2026.** In [Ramos, Hulak and de Queiroz, v2, §§2–4 and Appendix A](https://arxiv.org/html/2607.20765v2), compression to length $d\mid333$ sums entries in each residue class modulo $d$. It preserves the sum and selected Fourier values. Satisfying the resulting conditions need not give a lift to signs. A fixed common multiplier group $H$ requires $a_{ui}=a_i$ and $b_{ui}=b_i$ for every $u\in H$ and every $i$. Compression modulo 3 forces $u\equiv1\pmod3$, since otherwise 668 would be a sum of two integer squares. The kernel has order 108. Of its 30 subgroups the paper excludes 21, including all 19 of order at least nine. For the last order-nine case, orbit restrictions on the nine residue sums contradict a compressed lag condition.

The paper leaves IDs 0, 1, 2, 3, 4, 5, 7, 9 and 10 undecided. A [separate report](https://github.com/iwnlcern/lp333-fixed-multiplier-exclusions/tree/abc251bdf030605314fefbedeaadfd984bb4cd99) claims exclusions of 2 and 7 using the original shift-111 certificate and of 9 and 10 by congruences. [Another argument](https://gist.github.com/hypnopump/9adcc1ecece6b14bcb1a4edd071c63b5) also addresses 9 and 10. These overlapping claims have not been independently checked here. Even taken together they leave the trivial group (ID 0) and other small groups.

**Resolution.** A witness gives both full sequences and exact integer checks of both sums and all 332 lags. A negative answer must cover all sign pairs, including ones with no nonidentity common multiplier. No unrestricted resolution was located.

<a id="m42"></a>

### 42. Ten Layers — optimal sorting depth on 18 inputs

**Question.** Is $D(18)$, the minimum number of parallel comparison layers needed to sort 18 keys, 10 or 11? A network fixes every layer before seeing the input. A layer may leave wires idle and compares disjoint pairs $i<j$ at any distance, sending the minimum to $i$ and the maximum to $j$. Depth measures sequential latency. Size counts all comparators.

**Bounds checked 11 December 2026.** [Ehlers and Müller, Theorem 1 and §5](https://arxiv.org/abs/1501.06946) establish $D(17)=10$. Fixing wire 18 to a maximum keeps it there, so its comparisons can be erased to give a 17-wire sorter of no greater depth. Hence $D(18)\ge10$. [Dobbelaere’s 78-comparator network](https://bertdobbelaere.github.io/sorting_networks.html#N18L78D11) achieves 11 layers. [Leaps in Bounds](https://leapsinbounds.org/constants/sorting-network-depth-18/) records the checked upper construction and the lower bound of 10. The remaining question is whether one parallel step can be saved, with no limit of 78 on the size.

**Resolution.** A ten-layer witness must list all pairs, satisfy the layer rules and sort all $2^{18}=262{,}144$ binary inputs. The zero-one principle applies because thresholding commutes with every comparator and can expose any inverted output pair. To establish 11, an impossibility proof must exhaust every legal ten-layer network, justify each symmetry reduction and supply checkable exclusions, including certificates for any computational cases. Idle layers allow padding shorter networks.

<a id="balan-wang"></a>

## Balan–Wang stability for real phase retrieval

For $m\ge2$ consider every full-spark real $(2m-1)\times m$ matrix with largest Euclidean row norm one. Let $\omega(A)$ be the least singular value minimized over all square row blocks. Does $\omega(A)\le C\beta^m$ hold with absolute $C>0$ and $0<\beta<1$?

**Resolution criterion.** A universal proof must cover all deterministic measurement designs. A counterexample requires an unbounded sequence with $\log(1/\omega(A))=o(m)$. The Gaussian rate and bounds on specified sign classes do not decide the supremum.

**Partial results, 24 December 2026.** The [study](problems/balan-wang/) proves an inverse-square upper bound, a necessary exponential base above 0.4784266948571 and an obstruction when a nonnegative subspace has dimension proportional to $m$. The optimum is determined in dimensions two through four. The [distortion calculation](problems/balan-wang/criteria.pdf) solves the seven-row problem with orthonormal columns, with total energy control and for clipped least squares. [Near-square bounds](problems/balan-wang/near.pdf) include the exact six-row optimum in dimension three. The [recovery analysis](problems/balan-wang/recovery.pdf) gives sharp small-noise guarantees and the worst amplification of clipped amplitude least squares. The separate fixed-surplus Conjecture 5.2 is disproved at three extra rows. [Verification](problems/balan-wang/verification.md) · [Unresolved step](problems/balan-wang/status.md)

See [Balan and Wang, Conjecture 5.1](https://www.cscamm.umd.edu/publications/ACHA2015paper_CS-16-05.pdf#page=16) and [Randomstrasse101, Problem 20](https://randomstrasse101.math.ethz.ch/posts/StablePhaseRetrieval/).

<a id="cubic-biclique"></a>

## Antiferromagnetic biclique maximization for cubic graphs

**Cubic case proved in a preprint and verified in Lean 4, December 2026.** For a finite simple 3-regular graph $G$ and a real symmetric entrywise nonnegative matrix $H$ with exactly one positive eigenvalue counting multiplicity, let $Z(G,H)$ sum the edge-weight products over all spin assignments. The [paper](problems/cubic-biclique/paper.pdf) proves $Z(G,H)^6\le Z(K_{3,3},H)^{|V(G)|}$. If $H$ has rank greater than one, the bound gains a factor strictly below one per triangle. Theorem 1.2 also gives an exponential loss in the number of vertices outside $K_{3,3}$ components, characterizing equality. Theorem 1.3 determines the optimal exponential rate up to absolute constants, uniformly in the number of spins. Lemma 2.1 normalizes the spin law, Proposition 3.1 controls a four-cycle with a common neighbour, and Theorem 4.3 removes triangles while preserving the common measure on surviving triangles.

**Scope.** This settles the degree-three restriction of [Sah, Sawhney, Stoner and Zhao, Conjecture 1.16](https://arxiv.org/pdf/1809.09462v3#page=7). The [irregular obstruction of Kripner et al.](https://hexagonmath.org/2610.00241v1) uses three different degrees on one triangle. The proof does not settle the regular question in every degree or the general double-cover comparison. [Result and contributions](problems/cubic-biclique/) · [Source bundle](problems/cubic-biclique/arxiv.tar.gz) · [Exact checks](problems/cubic-biclique/checks/README.md) · [Lean proof and replay](problems/cubic-biclique/lean/) · [Prior work](problems/cubic-biclique/prior-work.md)

<a id="off-diagonal-books"></a>

## Off-diagonal books sharing a triangle

**Question.** Let $B_m^{(3)}$ consist of $m$ copies of $K_4$ with a common triangle and distinct page vertices. For $c=(\sqrt[3]{3}-1)^3$, does $R_n=r(B_{\lfloor cn\rfloor}^{(3)},B_n^{(3)})$ satisfy $R_n/n\to3$ or is the limit superior larger?

**Verified prior resolution, 20 December 2026.** [Lulu Dai, Chunchao Fan and Qizhong Lin, Theorem 1.1](https://arxiv.org/pdf/2612.18277#page=3) gives the upper bound for the ceiling at the crossover. Page deletion and three blue cliques of order $n+2$ give $3n+7\le R_n\le 3n+o(n)$ for large $n$. The [verification record](problems/off-diagonal-books/) checks both classical constructions and the proof for arbitrary colourings. Lean checks the application with the authors’ upper bound as a hypothesis. The [shared-edge case](https://arxiv.org/abs/2610.38515) has a different spine.

<a id="topp-68"></a>

### TOPP 68 · Rollable Hamiltonian cycles on a fully labelled rectangle

**Question.** Can a standard die visit every cell once, show its label on top and roll back to the first cell in the initial orientation? The start is free. [Buchin et al., §§2.1 and 4.2](https://erikdemaine.org/papers/DiceRolling_CCCG2007/paper.pdf#page=17) specify full-state closure.

**Verified prior resolution, 24 December 2026.** NP-complete. The [cycle preprint signed “Nobody” in riderdecade’s repository](https://github.com/riderdecade/topp-68-rolling-die-hamiltonian-cycle/blob/b7da17d48b0ad2518e8e4d4979394a84dd47e213/paper/paper.pdf) restores the background at the top of [Luka Uljaj’s path boards](https://github.com/luljaj/rolling-die-np/tree/e66bec0db4b21567cfb6b5411a1b718ccc0cec54). The [TOPP status](https://topp.openproblem.net/p68) dated 11 December predates the cycle proof. The [verification record](problems/topp-68-rolling-die/) gives both directions, the [Lean statement check](problems/topp-68-rolling-die/Acceptance.lean) and a [six-cell separation](problems/topp-68-rolling-die/Closure.lean) from the weaker top-only rule.

<a id="irving-leather-power-of-two"></a>

## Irving–Leather power-of-two conjecture

**Paused on 20 December 2026 with partial results.** At sixteen the [consolidated preprint](problems/irving-leather-power-of-two/extensions/paper.pdf) gives **195,472 ≤ M(16) ≤ 433,339** using [Atashbar's estimates](https://github.com/tatashbar/cost-of-a-missing-stable-pair/tree/fd49202220486f0ab53c4bd7c5f66478db7ed565). The maximum is 195,472 for full layers of arbitrary cycles and for complementary ranks. At every power of two from eight onwards, the binary lists remain optimal when every participant reorders every aligned block of eight independently. [Source](problems/irving-leather-power-of-two/extensions/paper.tex) · [Submission package](problems/irving-leather-power-of-two/extensions/arxiv.tar.gz) · [Verification and credit](problems/irving-leather-power-of-two/extensions-verify.md). The [full-layer proof](problems/irving-leather-power-of-two/layers/paper.pdf) classifies equality and the [group argument](problems/irving-leather-power-of-two/groups/paper.pdf) proves the sharp loss for a family omitting a pair. The unrestricted upper estimate is computer-assisted. The stronger numerical estimates have no end-to-end Lean proof.

**20 December 2026.** The [antichain criterion](problems/irving-leather-power-of-two/separators/paper.pdf) gives the sharp maximum 195,472 at sixteen when, for a balanced split, exchanges meeting both halves are pairwise incomparable. If some man misses those exchanges the bound is 190,110. The [audit](problems/irving-leather-power-of-two/separators-verify.md) covers the corrected last two budgets. The [maximal orders theorem](problems/irving-leather-power-of-two/embeddings/paper.pdf) constructs $n^{\Theta_\epsilon(n^2)}$ different orders up to isomorphism within a fixed relative loss $\epsilon$ of the construction count, strictly below that count, with no increasing injection into any full-layer instance. The [formal proofs](problems/irving-leather-power-of-two/embeddings-verify.md#lean-4) establish the rigidity argument on ideals. The remaining task at sixteen includes histories with comparable exchanges across every balanced split. A proof by reducing to full layers must go beyond increasing injections.

**20 December 2026.** The [crossing-layer proof](problems/irving-leather-power-of-two/bridges/paper.pdf) gives the conjectured maximum and the sharp missing-pair bound for recursive histories in which each middle layer covers both halves and each of its events meets both. It extends Atashbar's complete reach condition to a partial matching of missing paths at each interior eight-man block. At sixteen, only one division with a crossing layer is needed. The [checks](problems/irving-leather-power-of-two/bridges-verify.md) include two terminal calculations and a Lean proof of the quadratic certificate. The subsequent antichain criterion handles the first issue at sixteen, when some lines miss the crossing.

**20 December 2026.** The [nested-window argument](problems/irving-leather-power-of-two/windows/paper.pdf) gives 195,472 ≤ M(16) ≤ 434,560 for complete strict preferences. It bounds how many exchanges can become incomparable when a run on one line is shortened at either end. The two directions consume disjoint partnerships among a shared group. The [audit](problems/irving-leather-power-of-two/windows-verify.md) records two enumerations, the rational combination of Atashbar’s certificates and the precise Lean scope. The largest upper estimate occurs with 119 events and 54 steps between full cuts, including a change of at least three swaps.

**19 December 2026.** The [full-cut paper](problems/irving-leather-power-of-two/gates/paper.pdf) gives 195,472 ≤ M(16) ≤ 440,937 for complete strict rankings. The proof uses [Atashbar, version 1.7](https://github.com/tatashbar/cost-of-a-missing-stable-pair/tree/fd49202220486f0ab53c4bd7c5f66478db7ed565) and improves the bound 445,299 there and his announced 442,016. A history at this order has at most 1,713 antichains of eight events, as he announced. Equality forces exactly 195,472 ideals. The [replay](problems/irving-leather-power-of-two/gates-verify.md) records two computations of the table, the cited external inequalities and partial Lean verification. The proof does not rely on either announcement.

**19 December 2026.** [Lean](problems/irving-leather-power-of-two/lean/BinaryProfile.lean) verifies the exact construction count at every power of two. [ProfileUpper](problems/irving-leather-power-of-two/lean/ProfileUpper.lean) proves $M(n)\le(581/200)^n$ from complete strict rankings. This is weaker than Atashbar's new $2.475842407^n$ bound. The [width paper](problems/irving-leather-power-of-two/width/paper.pdf) proves $4J<a_k$ for histories of width at most $n/5$ at powers of two $n\ge4$. Its [verification record](problems/irving-leather-power-of-two/width-verify.md) distinguishes the two formal and computational arguments.

**17 December 2026.** [Minimum support](problems/irving-leather-power-of-two/prefixes/paper.pdf) gives a sharp lower bound on the sum of support sizes with individual rank cutoffs. Equality at one common cutoff forces complete blocks joined in equal pairs. When all partnerships occur, the mean number of men's changes reached from an initial couple is at least $2(n^2-1)/3$, with equality possible exactly at powers of two. [Lean and replay](problems/irving-leather-power-of-two/prefix-verify.md) cover the inequalities and finite checks. The classification is a written proof. A single direction allows staggered crossings, so a common middle layer still needs justification.

**Priority correction, December 17.** [Jamar Johnson](https://github.com/alchemist2014/unrestricted-stable-matchings-8/blob/ccd0dd7662cf3cedb30f20b439616438bd6debb3/proof.md) established the unrestricted order-eight maximum on November 30. The [replay](problems/irving-leather-power-of-two/prior-work.md) checks his signed inequalities. [Lean 4](problems/irving-leather-power-of-two/lean/EightCertificate.lean) now gives the exact value 268 for the strict XOR example. [Tohid Atashbar](https://github.com/tatashbar/cost-of-a-missing-stable-pair/tree/09cdbffff201fe9959c7af30f0f8e4e099321213) reports a sharp 248 with a missing pair at eight and 476,139 as an upper bound at sixteen. The unrestricted target is still 195,472 at sixteen.

**17 December 2026.** [Branching on initial swaps](problems/irving-leather-power-of-two/branching/paper.pdf) gives M(n) < 2.575ⁿ for unrestricted profiles and M(16) ≤ 775,491. It combines the first omitted swap among up to three with the meeting-time estimates. The [replay and audit](problems/irving-leather-power-of-two/branch-verify.md) cover all finite comparisons for the two parameter sets, direct stability checks through five couples, and the Lean scope. [LaTeX package](problems/irving-leather-power-of-two/branching/arxiv.tar.gz).

**17 December 2026.** The [two-swap theorem](problems/irving-leather-power-of-two/contacts/paper.pdf) gives the sharp count 195,472 on sixteen couples for histories bounded by full swap cuts with a chain changing two swaps at a time. A chain of 56 strict advances suffices. The [verification record](problems/irving-leather-power-of-two/contacts-verify.md) includes two independent enumerations, Lean kernel checks and complete strict examples outside full layers. The unrefereed proof also bounds the shifted antichain coefficients and identifies equality.

**16 December 2026.** The [proof by changes of cut](problems/irving-leather-power-of-two/changes/paper.pdf) gives the unrestricted eight-couple value 268 and six classes of maximizers. Its numerical input reduces to 55 local words and a table of short polynomial comparisons. The [checks](problems/irving-leather-power-of-two/changes-verify.md) include the four-couple calculation in Lean and a direct test of all 384 normalized attaining profiles. The new [four-partner bound](problems/irving-leather-power-of-two/degree/paper.pdf) allows arbitrary order with at most four stable partners per person. The [verification record](problems/irving-leather-power-of-two/degree-verify.md) specifies the scope of Lean. Neither manuscript has been refereed.

**15 December 2026.** The [interval proof](problems/irving-leather-power-of-two/interval/paper.pdf) gives a bound for orderings of the translations of any abelian group of power-of-two size under a complete-reach condition, which general strict preferences need not satisfy. It also bounds the ideal count by a_k E/n² for histories with complete reach and power-of-two component sizes on every interval, allowing idle participants. The [250-matching obstruction and checks](problems/irving-leather-power-of-two/interval-verify.md) show why reaching all participants in the whole history is insufficient.

**15 December 2026.** For all complete strict profiles at powers of two the canonical construction maximizes the [rank generating polynomial](problems/irving-leather-power-of-two/rank/paper.pdf) on 0 < q ≤ 1/2 and q ≥ 2. Its first differing coefficient is larger, with a sharp degree bound 2(n²−1)/3. The [Lean checks and replay](problems/irving-leather-power-of-two/rank-verify.md) include the reduction from actual preferences. The proof loses its extension bound at q = 1.

**15 December 2026.** The [meeting-time bound](problems/irving-leather-power-of-two/delay/paper.pdf) gives M(n) < 2.614ⁿ for every positive n and a degree-dependent inequality. This improves on the 2.81ⁿ bound of [Ghorbani and Mnich](https://arxiv.org/abs/2611.06494) using their branch test. At sixteen the finite weights give 195,472 ≤ M(16) ≤ 1,032,648. [Arithmetic, Lean checks and review](problems/irving-leather-power-of-two/delay-verify.md).

**16 December 2026.** The [even-cycle theorem](problems/irving-leather-power-of-two/rounds/paper.pdf) gives exactly 195,472 for full layers of even cycles on sixteen couples, including all translation schedules of groups of order sixteen. A compatible Euler tour preserves the bounds on isolated sets. The [replay](problems/irving-leather-power-of-two/rounds-verify.md) checks 6,202 consecutive-layer graphs, the shifted polynomial and all 195,472 attaining bijections. The coefficient comparison propagates to every iterated double. Extending it requires handling odd cycles and participants sitting out a layer.

**Remaining question at pause.** Prove or disprove M(16) = 195,472 and the [full statement](problems/irving-leather-power-of-two/). The two-swap reduction still needs a treatment of larger changes of cut, arbitrary exterior rotations and histories without any full cut. A swap history at a power of two with antichain polynomial above (1+√3)^(n−1) at √3 would instead give counterexamples after sufficiently many doublings.

<a id="star-chromatic-index"></a>

### Star chromatic index of subcubic multigraphs

Does every finite loopless multigraph of maximum degree at most three admit a proper six-edge-coloring in which every simple four-edge path and four-cycle uses at least three colors? Parallel edges count separately. The [source statement](https://lefttosolve.com/p/opg-star-chromatic-index-of-cubic-graphs) is attachment board #24. Repository entry 24 remains P versus NP.

[Bounded pilot and status check](problems/star-chromatic-index/) · [Pilot ceiling](problems/star-chromatic-index/ceiling.md). The checkpoint concerns encoding validation. Resolution requires a general proof or a verified graph excluding every six-coloring.

[Parallel-edge reduction attempt](problems/star-chromatic-index/parallel-replacement.md) · Restoring a doubled edge can require exterior recoloring even when both new stub colors are free. The universal conjecture remains open.

[Bridge gluing and doubled segments](problems/star-chromatic-index/bridges.md) excludes non-pendant bridges in a minimum-order counterexample. The nonseparating case remains open.

[A limit of Tait refinements](problems/star-chromatic-index/tait-refinement.md). A ten-vertex cubic graph admits five star colors but needs seven when the coloring refines any proper three-edge-coloring.

[Matching and cycle palettes](problems/star-chromatic-index/matching-palettes.md). Petersen and K₃,₃ require different six-color splits. The connected two-edge sum admits two splits.

[Two-edge cuts](problems/star-chromatic-index/two-edge-cut.md). A minimum counterexample cut with smaller non-triple capped shores requires both shores to have star index six. Cubic examples show why arbitrary six-colorings need interior recoloring.

[Doubled edges on short cycles](problems/star-chromatic-index/short-doubled-cycles.md). No minimum-order counterexample has a doubled edge on a triangle, square or pentagon. A fixed-exterior obstruction occurs on a six-cycle.

[Triangle expansion](problems/star-chromatic-index/triangle-expansion.md). A five-color neighborhood in a star coloring of the contraction suffices for six after expansion at three distinct terminals.

[Common-neighbor reductions](problems/star-chromatic-index/common-neighbors.md). A minimum-order counterexample contains neither a diamond nor K₂,₃ as a subgraph.

[Cubic completion and perfect matchings](problems/star-chromatic-index/cubic-completion.md). It suffices to solve connected cubic graphs with a perfect matching. A narrower equivalent family has at most one bridge and a specified end component whenever it has a bridge.

[Extending a fixed cycle factor](problems/star-chromatic-index/factor-extension.md). Fixed three- and four-color factors can need eight and nine total colors. On Petersen every four-color factor reaches a six-color extension in at most three single-edge changes.

[Square subdivision](problems/star-chromatic-index/square-subdivision.md). Subdividing a triangle edge preserves six-colorability with at most two spoke changes, a sharp bound. A minimum counterexample has no square through a degree-two vertex.

[One-bridge ports and two-color repairs](problems/star-chromatic-index/pendant-repair.md). The exceptional port can be restricted to cycles of length at least five through it. One pair of color classes can be insufficient to free the port.

[Square factors and parallel pairs](problems/star-chromatic-index/square-factor.md) gives a sharp five-color bound for spanning square factors and six colors when disjoint squares and doubled pairs cover all degree-three vertices. The universal problem remains open.

[Matching contractions and covers](problems/star-chromatic-index/contraction-covers.md) gives the exact paired-trail test, a verified K₅ base case and a two-sheet obstruction persisting at arbitrarily large girth.

[Contraction repairs](problems/star-chromatic-index/contraction-repair.md) gives a sharp three-edge correction on K₅ splittings. A family with 2k layers requires exactly k individual contraction exchanges.

[Subdivisions and vertex partitions](problems/star-chromatic-index/subdivision-ports.md) gives sharp four-color bounds on once-subdivided simple cubic bipartite graphs and sufficient six-color criteria for crossing threads.

[Vertex palette reconstruction](problems/star-chromatic-index/palette-incidence.md) reduces the remaining search to vertex palettes, with linear-time decision for fixed palettes and at most two realizations per connected simple cubic graph.

[Heawood seven-color compression](problems/star-chromatic-index/heawood-compression.md) gives an exact six-edit distance and a three-class minimum that persists on finite covers.

[Unbounded bridge-port repairs](problems/star-chromatic-index/recursive-bridge-ports.md) gives arbitrarily high-girth one-bridge examples requiring unbounded repair radius and logarithmically many changes from prescribed shore colorings.

[Two three-port reductions](problems/star-chromatic-index/three-port-reductions.md) excludes punctured Petersen and Heawood subgraphs in minimum counterexamples and proves an exact five-color theorem for their arbitrary cubic replacements.

[Mixed matching and cycle construction](problems/star-chromatic-index/mixed-matching-blocks.md) gives exact index five for arbitrary cubic replacements by three types of block, even when a monochromatic connector matching would require six.

[Cube-cover cuts and replacements](problems/star-chromatic-index/cube-cover-cuts.md) excludes punctured finite covers of the cube, Petersen graph and Heawood graph from minimum counterexamples and gives a parity classification for four colors after vertex replacement.

[Spare-color insertion](problems/star-chromatic-index/separated-attachments.md) forces six colors even after spaced vertex deletions in a high-girth minimum counterexample and gives arbitrary-size separated cut reductions.

[Closer insertion sites and sharp edit bounds](problems/star-chromatic-index/close-insertion.md) restores a cubic vertex from five colors at separation four, handles a common pentagon pair, and proves two old-edge changes are optimal at separation six.

[Insertion from six colors](problems/star-chromatic-index/six-color-insertion.md) gives a sharp two-edit bound with different local vacancies and classifies the list sizes that guarantee simultaneous insertion. [Tree obstructions](problems/star-chromatic-index/six-list-trees.md) realize both failing boundary cases at arbitrary repair radius.

[Rare colors at large girth](problems/star-chromatic-index/rare-color-tree.md) shows that girth at least 4m+8 suffices if a cubic-vertex deletion has a six-coloring with a color used at most m times. [Forest deletion bound](problems/star-chromatic-index/forest-deletions.md) shows that girth at least 7k+1 suffices if deleting k vertices leaves a star five-coloring.

[Forest attachment with independent vacancies](problems/star-chromatic-index/independent-vacancies.md) needs one transfer per terminal and forces six colors in successive forward neighborhoods along one path in a high-girth minimum counterexample.

[Dense cube colorings](problems/star-chromatic-index/dense-cube.md) realize all six colors within three levels in every direction at arbitrarily large girth, with exact edit distances to four and five colors.

[Locally strong insertion](problems/star-chromatic-index/strong-insertion.md) restores a cubic vertex with at most one old-edge edit when its four-separated neighbors have strongly colored four-level neighborhoods. A 14-edge forest proves the edit bound sharp.

[Mixed forest repair](problems/star-chromatic-index/mixed-forest-repair.md) combines locally strong and locally vacant terminals in any tree. For m≥1, girth at least 4m+8 suffices if a cubic-vertex deletion has a star six-coloring with at most m bichromatic three-edge paths. [Prescribed cut colors](problems/star-chromatic-index/strong-prescriptions.md) handle an arbitrary star-colored inside with sufficiently separated locally strong exterior terminals.

<a id="apn-ccz"></a>

### APN family and CCZ-equivalence to permutations

**Question.** For each positive even $n$ and $a\in\mathbb F_{2^n}^{\times}$, put $F_a(x)=x^3+a^{-1}\operatorname{Tr}(a^3x^9)$, where the trace is absolute to $\mathbb F_2$. Is $F_a$ always CCZ-inequivalent to every permutation of $\mathbb F_{2^n}$?

**Scope and resolution.** CCZ-equivalence means that an invertible affine map of the input-output space over $\mathbb F_2$ carries one graph onto the other. A counterexample must specify $n,a$ and such a map whose image is the graph of a permutation. The universal assertion includes dimensions beyond the reported exclusions for $4\mid n$ and even $n\le24$.

**Sources:** [Source paper](https://arxiv.org/abs/2611.10269) · [Problem statement](https://lefttosolve.com/p/aist-apn-x3-trace-ccz-permutation).

**Verified prior written resolution, 2 December 2026.** [Proof and verification record](problems/apn-ccz/). Zz-Crypt’s 30 November Moore-moment and Walsh-space argument covers the remaining odd half-dimensions. Together with the prior small and doubly even cases it proves the exact assertion. The tracker still lists the universal Lean target as open.

<a id="adams-tournaments"></a>

### Ádám’s conjecture for tournaments

**Question.** Does every finite nontransitive tournament have an edge whose reversal strictly decreases the total number of simple directed cycles?

**Scope and resolution.** A tournament has exactly one directed edge between each pair of distinct vertices. Count cycles of all lengths once up to cyclic rotation. A counterexample must preserve or increase the total under every single-edge reversal. Thomassen’s disproof for general oriented graphs concerns a wider class.

**Sources:** [Open Problem Garden](https://www.openproblemgarden.org/op/adams_conjecture) · [Tournament target](https://lefttosolve.com/p/opg-adams-conjecture) · [Thomassen on oriented graphs](https://doi.org/10.1016/j.jctb.2023.01.005).

**Investigation paused, 20 December 2026.** The [consolidated paper](problems/adams-tournaments/shell.pdf) proves that in a strong counterexample every vertex of outdegree four must have at least seven vertices at directed distance two. The converse gives the indegree version. The local choice works for arbitrary exteriors. The [two checkers](problems/adams-tournaments/shell.md) cover 12,869 profiles and 780,672 profile and support pairs. Lean verifies the transfer inequality and the step to the original cycle convention given the counting hypotheses. The enumeration is external to Lean. [Source and certificate](problems/adams-tournaments/shell-arxiv.tar.gz) · [Current status and credit](problems/adams-tournaments/reversal-status.md)

**Remaining obstruction.** A smallest counterexample is strong of order at least fourteen with minimum indegree and outdegree at least four. The degree-four proof leaves open larger second neighborhoods once the two-step test fails. At larger minimum degrees neither extreme scorers nor the maximum drop in triangles give a universal selection rule. The prime case remains unresolved under the cut and score-order restrictions below.

**Small cuts, 20 December 2026.** In a strong counterexample, every cut with both shores of size at least three has at least eight arcs in either direction. Every nonempty set of at most seven vertices has at least four external out-neighbors and four external in-neighbors. Thus a three-vertex separator requires a first and a last strong component of order at least eight each. The assignment method tests a fixed set of reversals across all exteriors. The remaining problem includes larger ends at a three-vertex separator and prime tournaments of higher connectivity. [Paper](problems/adams-tournaments/terminal-cuts.pdf) · [LaTeX](problems/adams-tournaments/terminal-cuts.tex) · [Source and tests](problems/adams-tournaments/terminal-cuts-arxiv.tar.gz) · [Verification](problems/adams-tournaments/terminal-cuts.md)

**Partial results, 16 December 2026.** The [order-thirteen theorem](problems/adams-tournaments/thirteen.pdf) raises the minimum counterexample order to fourteen. At minimum semidegree four or five, take a minimum outdegree tail after passing to the converse if necessary. Maximizing the full head outdegree among common-out-neighbor counts at least two works at order thirteen. All nine exceptions to unrestricted choice among those heads have proper modules. The arbitrary choice can fail at fourteen even in a prime tournament that stays strong after three deletions. [LaTeX](problems/adams-tournaments/thirteen.tex) · [Source and checks](problems/adams-tournaments/thirteen-arxiv.tar.gz) · [Census](problems/adams-tournaments/thirteen.md)

**Stable vertices, 20 December 2026.** For every sufficiently large order $n$ and $256\le D\le\epsilon n$ with $\epsilon$ sufficiently small, the maximum number of stable vertices among prime tournaments of score range at most $D$ is between $(D-11)/4$ and $1+\lfloor D/2\rfloor$. Stability means that every single reversal at that vertex preserves or increases the total. Even both unique extreme scorers can be stable. The two sufficient marked-path inequalities proposed in [pull request 326220](https://github.com/lefttosolve2/open-math-agents/pull/326220/files) fail on a common prime tournament with different markings. A global argument has to allow a different pivot. [Article](problems/adams-tournaments/extreme.pdf) · [Source](problems/adams-tournaments/extreme-arxiv.tar.gz) · [Verification](problems/adams-tournaments/extreme.md)

**Local density in score order.** Take a rise of maximum span $G$ in order of nondecreasing outdegree. The ranks within $102G$ of its tail in a strong counterexample induce a tournament requiring at least $G^{2-\epsilon}$ reversals for transitivity, for each fixed $\epsilon>0$ and sufficiently large $G$. The same argument bounds $G$ by $O_\epsilon(m^{1+\epsilon})$ when some order has at most $m$ disjoint rises across each cut. Investigate the remaining concentrations of rises and the bounded-span case. A unique maximizer of the interval score can increase the total. [Paper](problems/adams-tournaments/sparse.pdf) · [LaTeX](problems/adams-tournaments/sparse.tex) · [Source and tests](problems/adams-tournaments/sparse-arxiv.tar.gz) · [Verification](problems/adams-tournaments/sparse.md)

**Local span bound.** For an interval of length $D$ covered by a backward arc, let $d$ be the largest individual incidence among backward arcs meeting the interval. If there is no decreasing reversal on a backward arc with positive overlap, $D<d\,2^{450+20\sqrt{\log_2 d}}$. In a counterexample of degreewidth $w$ every upward outdegree gap is $O_\delta(w^{1+\delta})$ for every $\delta>0$. [Paper](problems/adams-tournaments/span.pdf) · [LaTeX](problems/adams-tournaments/span.tex) · [Source and checks](problems/adams-tournaments/span-arxiv.tar.gz) · [Prime family](problems/adams-tournaments/span.md)

**Further reductions, 15 December 2026.** The [status check](problems/adams-tournaments/reversal-status.md) found no complete tournament resolution. For every deletion of $k\ge1$ vertices from a strong counterexample, the remaining strong components of orders $s_i$ satisfy $\sum_i\min(s_i,b)\le294912k\sqrt{b(b+\log(10k))}$ for all integral $b\ge1$. In particular the directed cycle rank must be $\Omega(\log n)$. [Paper](problems/adams-tournaments/components.pdf) · [Source and checks](problems/adams-tournaments/components-arxiv.tar.gz) · [Verification](problems/adams-tournaments/components.md)

**Outdegree rule.** A signed gap at least $499/500$ of the maximum suffices for strict descent at every length threshold in sufficiently large nearly regular tournaments. This gives a choice in any such module independent of all exterior vertices, with strictness at every threshold when the ambient tournament is strong. [Paper](problems/adams-tournaments/score-gaps.pdf) · [Source and checks](problems/adams-tournaments/score-gaps-arxiv.tar.gz) · [Verification](problems/adams-tournaments/score-gaps.md)

**Failure in general.** Do not use the maximum drop in triangles as a universal selection rule. In [paired strong prime tournaments](problems/adams-tournaments/gap-pair.pdf), every labelled score and every arc incident with the two ends of the unique maximizer agree. Reversal increases all upper tails in one and decreases all in the other. Other arcs decrease both. [Source and checks](problems/adams-tournaments/gap-pair-arxiv.tar.gz) · [Evidence and Lean scope](problems/adams-tournaments/gap-pair.md)

**Partial results, 12 December 2026.** [Paper](problems/adams-tournaments/dense-cuts.pdf) · [LaTeX](problems/adams-tournaments/dense-cuts.tex) · [Source package](problems/adams-tournaments/dense-cuts-arxiv.tar.gz) · [Verification record](problems/adams-tournaments/dense-cuts.md) · [Lean 4](problems/adams-tournaments/lean/dense/README.md). The unrestricted tournament question remains open. Every nontransitive tournament through [order twelve](problems/adams-tournaments/twelve.md) has a decreasing reversal. Along any sequence of strong counterexamples of increasing order the feedback arc number satisfies $n/20<b(T)=o(n^2)$, and deleting $k$ vertices to reach transitivity requires $n\le8k^2-6k+1$. The bounds include prime tournaments. Every arc decreases every upper tail of lengths in sufficiently large regular tournaments. There are new tests for large modules, many separating vertices and cuts with dispersed backward arcs. The [two prime basin obstructions](problems/adams-tournaments/basin-cuts.md) admit six individually decreasing reversals at every length. A separate prime family rules out approximate selection by logarithmic scaling quotient.

**Local reduction.** [Paper](problems/adams-tournaments/unbounded-shores.pdf) · [LaTeX](problems/adams-tournaments/unbounded-shores.tex) · [Source package](problems/adams-tournaments/unbounded-shores-arxiv.tar.gz) · [Checks](problems/adams-tournaments/unbounded-shores.md). Fix $a>0$. In a counterexample every sufficiently large induced part $D$ of order $h$ with $b(D)\ge a h^2$ needs linearly many vertex-disjoint returns of length two or three. For every three-part order with $D$ in the middle, at least $\max\{c_a h^{3/2},h^2\exp(-C_a n/h)\}$ arcs go backward between the parts, and some vertex has at least $c_a h$ such incidences. The exterior may be arbitrarily large. These results include prime tournaments. In both certified prime basins exactly one split of the designated exterior has only increasing backward reversals.

**Transitive chain.** [Paper](problems/adams-tournaments/chain-packing.pdf) · [LaTeX](problems/adams-tournaments/chain-packing.tex) · [Source and checks](problems/adams-tournaments/chain-packing-arxiv.tar.gz) · [Verification](problems/adams-tournaments/chain-packing.md). Suppose deleting $k$ pivots leaves a transitive chain of order $m$. Let $W$ sum their maximum error distances against the chain as in Theorem 1.1. A strong counterexample requires $m\le65536\sqrt{kW}$. If the full order has all backward endpoints among the pivots, it requires $m+k<11k$. The radius bound handles an infinite family of prime tournaments with unbounded minimum semidegree beyond the earlier quadratic deletion test.

**Long backward arcs.** [Paper](problems/adams-tournaments/long-arcs.pdf) · [LaTeX](problems/adams-tournaments/long-arcs.tex) · [Source and tests](problems/adams-tournaments/long-arcs-arxiv.tar.gz) · [Verification](problems/adams-tournaments/long-arcs.md). For any deletion of $k$ vertices leaving a transitive chain of size $m$ in a strong counterexample, $m\le294912 k\sqrt{\log(\min(n,5k))}$. This removes the radius condition from a near-linear bound and forces every maximal family of disjoint directed triangles to have size $\Omega(n/\sqrt{\log n})$. The proof works for prime tournaments. A strong prime example of order eight defeats the rule of simply reversing the maximizing arc.

**Remaining obstruction.** A growing family of strong counterexamples must have feedback vertex number $\Omega(n/\sqrt{\log n})$. Treat the subquadratic regime where the normalized incoming counts of all sorted indegree prefixes tend uniformly to zero. The distance argument then has no linear-sized part from a positive interval. The public [arc-connectivity-three proof](https://github.com/lefttosolve2/open-math-agents/pull/257394) leaves the [case of arc-connectivity at least four](https://lefttosolve.com/p/opg-adams-conjecture.R3.H2).

**Earlier results.** [Problem folder and reproducible checks](problems/adams-tournaments/). [Odd-cycle packings](problems/adams-tournaments/odd-packing.md) determine mixed-cycle reversal profiles, and reflected triangles give exact lengthwise descent in every surrounding tournament containing the reflected module. [Module size and exterior matchings](problems/adams-tournaments/module-matching.md#high-cycle-lengths-and-arbitrary-upper-tails) force strict mean descent at the longest lengths and, for larger modules, in every upper tail. [Strict mean descent at every length](problems/adams-tournaments/cut-vertex.md#strict-descent-in-the-mean-at-every-length) holds on one fixed set of edges at any separating vertex of a strong tournament. [Pivot attachments through base order nine](problems/adams-tournaments/pivot-shadow.md#uniqueness-on-a-degree-level-through-nine-base-vertices) have at most one stable attachment at each degree, with an exact component reduction for larger bases. [Random fixed-degree attachments](problems/adams-tournaments/pivot-shadow.md) yield a decreasing incident edge with probability tending to one uniformly over the base tournament and frozen incidences. [Reflected triangles](problems/adams-tournaments/reflected-triangle.md) give three decreasing reversals in regular extensions of unbounded order. [Random attachments to every fixed remainder](problems/adams-tournaments/attachment-antichain.md) give strict total descent at a designated edge with probability approaching one half uniformly. [Residual symmetries](problems/adams-tournaments/endpoint-orbits.md) certify lengthwise descent even with shortcuts and give a uniform probability estimate for two-vertex attachments to arc-transitive cores. [Switching and vertex extensions](problems/adams-tournaments/switch-round.md) give lengthwise descent for every nontransitive switching of a tournament with feedback vertex number at most one and every two-vertex extension of a regular carousel. [Every tournament through order eleven](problems/adams-tournaments/eleven-degree-full.md) satisfies the conjecture. A [module of order at most nine](problems/adams-tournaments/module-bound.md) that contains a cycle guarantees descent at any ambient order. [Cut and substitution results](problems/adams-tournaments/README.md#tests-on-a-vertex-deletion-and-on-three-cyclic-blocks) give further sufficient conditions. A smallest counterexample must be [strongly 3-connected](problems/adams-tournaments/separator-two-complete.md); the stronger [ordering property fails](problems/adams-tournaments/score-basin-harden.md). Every [cut with two nonsingleton shores](problems/adams-tournaments/minimum-cut-ratio.md) must have at least six backward arcs. A [fixed-score counting argument](problems/adams-tournaments/score-fibers.md) gives strict descent at a specified equal-score pair in a majority of realizations, with stronger aggregate bounds for repeated degrees and independent cyclic components. Every edge in every [regular tournament of order thirteen](problems/adams-tournaments/regular-completion.md) removes at least 36,493 cycles when reversed. Every nonidentity automorphism of a counterexample must [move at least nine vertices](problems/adams-tournaments/orbit-pair.md#compensation-when-both-exterior-paths-exist). [Two cyclic triples](problems/adams-tournaments/triangle-pair.md) with the exterior uniform on each force descent for arbitrary cross edges. A [signed disjoint-path theorem](problems/adams-tournaments/colored-linkage.md) proves descent in the two residual mixed-triple cores for every binary exterior. Every sufficiently large regular tournament has a decreasing edge for each [odd length cutoff up to one tenth of √(n log n)](problems/adams-tournaments/regular-collision-window.md). Every Hamiltonian tournament through order nine has [one reversal decreasing every upper tail of cycle lengths](problems/adams-tournaments/hamilton-tails.md). Every [uniquely Hamiltonian tournament](problems/adams-tournaments/unique-hamilton.md) admits two reversals that strictly decrease every cycle length. [Proportional chain expansions](problems/adams-tournaments/chain-robust.md) retain simultaneous upper-tail descent after any bounded number of arc changes. [Fixed exceptional vertices](problems/adams-tournaments/chain-exceptions.md) with uniform incidence to each growing chain also preserve simultaneous upper-tail descent in strong expansions. [Any fixed number of exceptional vertices](problems/adams-tournaments/arbitrary-exceptions.md) may have arbitrary incidences at every chain rank. The [limiting density of common upper-tail descents](problems/adams-tournaments/chain-density.md) holds uniformly for comparable growing chains. Every proper module of a strong counterexample occupies less than [the fraction (√8−1)/(√8+1)](problems/adams-tournaments/module-short-paths.md) of its vertices. Every tournament of [directed clique number at most two](problems/adams-tournaments/backedge-order.md) admits a strictly cycle-decreasing route to transitivity. Through order nine every [nearest transitive target](problems/adams-tournaments/median-descent.md) has a strictly cycle-decreasing shortest route. [One exceptional vertex permits shortest lengthwise descent to every nearest target; two suffice to defeat longest-first at order eleven.](problems/adams-tournaments/median-apex.md) Deleting [four vertices to obtain a chain](problems/adams-tournaments/feedback-four.md) permits strict total-cycle descent to transitivity while preserving that deletion set. [Matchings at both ends of a transitive remainder](problems/adams-tournaments/boundary-matching.md) force common upper-tail descent for arbitrary middle incidences, including a regime with unbounded feedback number. In a [uniform random tournament](problems/adams-tournaments/random-score-descent.md), asymptotically half the edges strictly decrease every cycle length simultaneously with overwhelming probability.
