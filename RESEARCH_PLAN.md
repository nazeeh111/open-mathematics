# Research source plan

Prepared 29 November 2026. Companion to `Research_Goals_Complete.md`.

This file supplies the descriptions, exact targets, binding definitions, resolution criteria and primary references. It is reference material for the goals, not another research task. Goal 00 stores the relevant section in each repository as `RESEARCH_PLAN.md`.

**Provenance:** These targets and source links are carried forward from the supplied research goals. This is a statement-and-scope plan, not a new verification that every problem remains open. Each executable goal requires a current status check. The extra primary-source checks in this revision concern only the conventions for mathematics 12 and 13. A lack of a found solution would not establish that nobody else is working on a problem.

The listed result folders are defaults for new work. Existing folders containing the same investigation should be preserved and linked instead. Setup only stores the plans/goals and indexes; it need not create empty research folders.

## Mathematics — nazeeh111/open-mathematics

**Research IDs:** 01–19, 21–39. Goal 20 is the later methods project, not a twentieth conjecture. Status at setup remains whatever existing evidence supports; an unstarted target is a plan, not a result.

| ID | Research target | Default result folder |
| --- | --- | --- |
| [01](#m01) | Minimum base for relation algebra 61_65 | [Resolved · 21-point representation](problems/01-relation-algebra-61-65/) |
| [02](#m02) | Binary avoidability of ABCDADC.CDADCBA | [Resolved · index 2](problems/02-formula-avoidability/) |
| [03](#m03) | Five-cut tangram avoidance | [Resolved · t(5) = 5](problems/03-five-cut-tangrams/) |
| [04](#m04) | Character tables and derived length | [Partial · minimum order at least 65536](problems/04-character-tables/) |
| [05](#m05) | The 2n−2 state-avoidance bound | [Disproved · superlinear state avoidance](problems/05-state-avoidance/) |
| [06](#m06) | Extremal total H1 persistence | `problems/06-extremal-persistence` |
| [07](#m07) | Golomb’s punctured de Bruijn conjecture | `problems/07-punctured-de-bruijn` |
| [08](#m08) | Order of the universal involution group G4 | `problems/08-universal-involution-group` |
| [09](#m09) | Complexity of 3×n map folding | [Partial · polynomial for polynomial strip-order counts](problems/09-map-folding/) |
| [10](#m10) | A new binary aperiodic Golay length | [Finite result · classified through 163](problems/10-golay-pairs/) |
| [11](#m11) | Smooth nonorientable four-genus of 11n36 | [Partial · locally flat genus 1, smooth genus 1 or 2](problems/11-knot-11n36/) |
| [12](#m12) | LOCC discrimination of three maximally entangled states | [Resolved · at most three classical messages](problems/12-locc-triples/) |
| [13](#m13) | Exact counting of simple polygonalizations | `problems/13-polygonalization-counting` |
| [14](#m14) | NP membership of pallet loading | [Partial · exponential block-list lower bound](problems/14-pallet-loading/separated-vacancies.md) |
| [15](#m15) | Two generators preserving group exponent | [Partial · verified through order 15,728,639 and structural criteria](problems/15-two-generator-exponent/) |
| [16](#m16) | Hamiltonian tetrahedralizations | `problems/16-hamiltonian-tetrahedralization` |
| [17](#m17) | Slope number at maximum degree four | `problems/17-degree-four-slopes` |
| [18](#m18) | Qubit minimum-output-entropy additivity | `problems/18-qubit-entropy-additivity` |
| [19](#m19) | Efficient convex tiles for the integer lattice | [Proof and verification](problems/19-integer-lattice-tiles/) |
| [21](#m21) | Hebbian learning stability | `problems/21-hebbian-learning-stability` |
| [22](#m22) | Multi-unit prophet inequality | [Computer-assisted proof and formal scope](problems/22-multi-unit-prophet-inequality/) |
| [23](#m23) | Polynomial-time proper learning of decision trees | [Partial result and checks](problems/23-decision-tree-learning/) |
| [24](#m24) | P versus NP | [Open · robust retrieval bounds](problems/24-p-vs-np/) |
| [25](#m25) | AME(8,6) on eight six-level systems | [Partial · 28 perfect cut pairs and six-site entanglement bounds](problems/25-ame-8-6/) |
| [26](#m26) | Rational 4×4 matrix multiplication in at most 47 products | [Partial · seven-term replacement obstruction](problems/26-rational-matrix-multiplication/) |
| [27](#m27) | Alon–Jaeger–Tarsi nowhere-zero vector conjecture | [Partial results](problems/27-alon-jaeger-tarsi/) |
| [28](#m28) | Catch-Up optimal draw | — |
| [29](#m29) | Minimum modulus for unique multiset sums | — |
| [30](#m30) | Latin-square imbalance at orders 1 modulo 3 | — |
| [31](#m31) | The real 6×3 Goreinov–Tyrtyshnikov–Zamarashkin problem | — |
| [32](#m32) | Morley tetrahedra with four equal cross edges | — |
| [33](#m33) | Four-color bound for 2-homogeneous cubic graphs | — |
| [34](#m34) | Vertex deletion and 1-isolation in triangle-free cubic graphs | — |
| [35](#m35) | Broom maximizers in ornamentation lattices | — |
| [36](#m36) | Nice gluing for four-generator numerical semigroups | — |
| [37](#m37) | Even-cycle decompositions of triangle-free 4-regular graphs | — |
| [38](#m38) | Rank-one 6×6 matrix recovery with 19 measurements | — |
| [39](#m39) | Birch–Swinnerton-Dyer rank conjecture | — |

Unnumbered target from attachment board #24 · [Star chromatic index of subcubic multigraphs](#star-chromatic-index).

Other unnumbered targets · [Irving–Leather power-of-two conjecture](#irving-leather-power-of-two) · [APN family and CCZ-equivalence to permutations](#apn-ccz) · [Ádám’s conjecture for tournaments](#adams-tournaments).

<a id="m01"></a>

### 01. Minimum base for relation algebra 61_65

**Result folder:** `problems/01-relation-algebra-61-65`.

**Result (29 November 2026).** A [21-point representation](problems/01-relation-algebra-61-65/) answers Question 7.2 negatively. The exact minimum remains undetermined here. [Paper](problems/01-relation-algebra-61-65/paper.pdf) · [Lean proof](problems/01-relation-algebra-61-65/lean/RelationAlgebra6165.lean)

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

**Result (29 November 2026).** [The exact value is $t(5)=5$](problems/03-five-cut-tangrams/). Length 32 forces a five-cut tangram on four letters. A 256-uniform code gives an infinite five-letter avoiding word. [Paper](problems/03-five-cut-tangrams/paper.pdf) · [Reproduction](problems/03-five-cut-tangrams/verify.sh) · [Lean proof of the exact theorem](problems/03-five-cut-tangrams/lean/ExactAudit.lean)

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

**Question.** In every complete, strongly connected, synchronizing deterministic finite automaton with state set $Q$, $|Q|=n\ge2$, does each state $q$ admit a word $w$ such that $|w|\le2n-2$ and $q\notin\delta(Q,w)$?

**Scope and resolution.** All three automaton hypotheses are binding. A counterexample must verify them and certify that no word within the bound avoids the chosen state. The source-plan correction preserves strong connectivity from the original Conjecture 5; the cited survey's Conjecture 2 must not silently replace that formulation.

**Sources:** [Original Kisielewicz–Kowalski–Szykuła paper](https://jakubkowalski.tech/Publications/Kisielewicz2016ExperimentsWith.pdf); [later survey, Section 2.2](https://arxiv.org/html/2608.24245v2#S2.SS2).

<a id="m06"></a>

### 06. Extremal total H1 persistence

**Result folder:** `problems/06-extremal-persistence`.

**Question.** Do the extremal filtrations specified in Section 7 of Beers–Botnan globally maximize total first-homology persistence among all graph filtrations from the empty graph on $n$ vertices to $K_n$ that add exactly one edge at each step, after taking flag complexes?

**Binding conventions.** Use the source's coefficient field, edge-count indexing and definition of total persistence. The target is SoCG Conjecture 34, corresponding to arXiv Conjecture 2. A result about nearby Conjecture 3 is not a resolution of this target.

**Resolution.** A proof covers all allowed filtrations and all applicable $n$. A counterexample supplies an allowed filtration with rigorously computed persistence exceeding the proposed extremum. Results for a restricted filtration class remain partial.

**Result.** [Counterexample on twelve vertices](problems/06-extremal-persistence/). The filtration through $K_{5,7}$ scores 520 over every field. The Section 7 filtration through $K_{6,6}$ scores 519. [Paper and proof](problems/06-extremal-persistence/paper.pdf).

**Source:** [Beers–Botnan, SoCG 2025 paper](https://doi.org/10.4230/LIPIcs.SoCG.2025.14).

<a id="m07"></a>

### 07. Golomb’s punctured de Bruijn conjecture

**Result folder:** `problems/07-punctured-de-bruijn`.

**Question.** For $n\ge1$, must every cyclic punctured binary de Bruijn sequence of length $2^n-1$ with ideal nonzero-shift periodic autocorrelation be an m-sequence, under the source's Section 7 conventions?

**Definitions.** Every nonzero binary word of length $n$ occurs exactly once as a cyclic window. Under $0\mapsto+1,\ 1\mapsto-1$, every nonzero-shift periodic autocorrelation equals $-1$. Preserve the source's m-sequence and equivalence conventions.

**Resolution.** Prove the implication for every allowed $n$, or give an exact sequence satisfying both premises and prove it is not an m-sequence. Ideal autocorrelation without the punctured de Bruijn condition is a different problem.

**Partial result.** [Evidence and reproducible checks](problems/07-punctured-de-bruijn/) cover orders one through ten. An order-eleven counterexample requires linear complexity at least 77. The general implication remains unresolved. The [resumed investigation](problems/07-punctured-de-bruijn/#structural-results-from-the-resumed-investigation) gives a lower bound on feedback changes and a parity criterion tested on hyperoval sequences. The [final window-first experiment](problems/07-punctured-de-bruijn/final/) identifies exact failed lags at orders eleven and fifteen.

**Source:** [Original cited article, Section 7](https://doi.org/10.1007/s10623-026-01841-x).

<a id="m08"></a>

### 08. Order of the universal involution group G4

**Result folder:** `problems/08-universal-involution-group`.

**Question.** Determine the order of the universal group $G_4$ generated by four involutions and satisfying $(xy)^4=1$ for every pair of involutions $x,y$ in the group, as specified in Kourovka 20.50.

**Scope and resolution.** Finiteness is not assumed: an exact finite order or a proof of infinitude resolves the target. The relation applies to all involutions, not just the four listed generators. A representation, finite quotient or presentation imposing only generator-pair relations does not by itself determine the universal group. Computational certificates must justify the universal upper and lower bounds they claim.

**Partial result (2 December 2026).** The largest finite image has exact order $2^{268}$ and class ten, with the law verified on all involution pairs. The full order is either $2^{268}$ or countably infinite. Two explicit subgroups are always finite, and their orders are simultaneously 2 and 4 exactly in the finite case. Six explicit ordinary word equalities suffice and are necessary for triviality of the finite residual $\gamma_{11}(G_4)$; their validity in the full group remains open. The first is equivalent to a marked subgroup having order 32, with 64 its only other possible order. The actual right subgroup is a central extension of its order-$2^{16}$ image by at most two independent involutions. An explicit obstruction excludes every admissible completion of the selected marked amalgam, even infinite ones. A corrected interchange of the original marks exchanges the two central words, so only the diagonal line can be the kernel of the map from the upper group if the actual right subgroup has order $2^{17}$. [Automorphism and order test](problems/08-universal-involution-group/balanced-mark-swap.md) · [Kernel-checked rank-three order and rank-four word equivalence](problems/08-universal-involution-group/rank-three-certificate.md) [Centralizer descent](problems/08-universal-involution-group/adjacent-centralizer-descent.md) An infinite group would have an infinite elementary abelian subgroup in the finite residual centralizing the three marked generators $a,b,c$. [Proofs, computational certificates and Lean verification](problems/08-universal-involution-group/).

Finiteness is also equivalent to exactly 256 distinct conjugates modulo a specified finite normal subgroup within eleven generator steps, or to a radius-four subgroup having order $2^{16}$. [Bounded conjugacy tests and verification](problems/08-universal-involution-group/orbit-horizon.md)

Six weight-six commutators generate an elementary abelian subgroup of exact order 64 in the universal group. The class-six local bound also proves the normal-closure commutation criterion for conjugators in one explicit subgroup. [Proof and finite-image check](problems/08-universal-involution-group/six-roots.md)

**Source:** [Kourovka Notebook, problem 20.50](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/12/21tkt.pdf#page=165).

<a id="m09"></a>

### 09. Complexity of 3×n map folding

**Partial results.** The unrestricted complexity remains open. A fold with at most $r$ middle runs after $k$ omissions can be recognized in $n2^{O(r+k+t)}$ time; splittable middle hinges give a separate MV-only bound. [Run search and subsequence obstruction](problems/09-map-folding/middle-runs.md) Recognition takes $n2^{O(h+t)}$ time for $h$ omissions from a physically monotone forced middle chain and $t$ equal-sign triple centers across the two seams. [Algorithm and proof](problems/09-map-folding/damaged-spine.md) Recognition takes linear time for an increasing middle row when both directed seam sign strings have runs of length at most two. [Proof and recognizer](problems/09-map-folding/short-seam-runs.md) Six-column blocks encode set disjointness across the two strips even with a forced monotone middle row. [Construction and Lean-checked block](problems/09-map-folding/row-disjointness.md) The MV-only recognizer runs in polynomial time in the width and the two strip topological-order counts, using an outerplanar graph of gap constraints. [Proof, implementation and verification scope](problems/09-map-folding/gap-runs.md) Lean verifies a half-integral signed LP solution, compatible folds of both strips and the absence of a full stack on the same thirteen-column input. The signed-crossing test fails even on the convex hull of genuine topological orders. [Balanced pair and triple](problems/09-map-folding/balanced-cancellation.md) Comparison hulls of actual folds have worst-case extension complexity $2^{\Theta(n)}$, and optimizing weighted layer preferences over genuine folds is NP-hard on a fixed family. [Linear-width construction](problems/09-map-folding/fold-correlation.md) Optimizing a weighted signed crossing score over hinge-respecting orders is NP-hard even on a fixed family of foldable grids. [Auxiliary optimization bound](problems/09-map-folding/signed-pricing.md) [Counterexamples and proofs](problems/09-map-folding/signed-lp.md) A signed LP solution coming from a total preorder always rounds to a fold. [Rounding and bounded-group search](problems/09-map-folding/weak-order.md) For columns with their middle cell between the outer cells, every locally valid completion folds precisely for profiles with consecutive orientation changes. [Classification and obstruction](problems/09-map-folding/orientation-profiles.md) A linear-time reduction gives width at most $13k+29$ for $k$ columns outside a longest interval with fixed per-row longitudinal directions, and $4k+3$ in the forced-order case. [FPT algorithm and witness lift](problems/09-map-folding/monotone-kernel.md) An isolated-pin family of exponential size at each width admits a linear-time recognition and witness algorithm. Opposite terminal choices yield acyclic minimal obstructions with one exceptional label on each seam at every odd width of at least five. [Classification and proof](problems/09-map-folding/pin-language.md) Constant and strictly alternating labels are exactly the horizontal seam patterns that guarantee row deletion for every locally valid completion. Unique strip topological orders admit quadratic recognition. At width $2m+4$ at least $\binom{m}{\lfloor m/2\rfloor}$ nonfoldable grids have every proper contiguous column submap foldable. Some foldable grids force linearly many switches between their left and right halves in every layer order, even at the exact midpoint. A nine-column strip pair requires an interior cut after arc-consistency pruning. Decoding three longitudinal paths gives $O^*(45.845^n)$ recognition time with linear working bits. One five-column assignment admits no genuine stamp trace along any Hamiltonian path. A disjointness reduction proves a matching one-pass space lower bound, including for bounded-error algorithms. Quadratic length in the number of marked middle-row cells is necessary and sufficient to realize all their orders. Fully labeled grids realize arbitrarily many independent clause tests. They also copy an unbounded vector of seven-state choices across a midpoint and, for even vector length, across arbitrarily many adjacent passes. [Proof and LRAT checks](problems/09-map-folding/mirror-register.md) Selecting crease labels independently in two-frame blocks can also reset marked bits while preserving all other comparisons. [Programmable reset theorem](problems/09-map-folding/programmable-resets.md) A 26-column map imposes a joint constraint on adjacent triples while retaining both full seven-state marginals. [Exact adjacent relations](problems/09-map-folding/paired-clause.md) Across 16 tested two-arm replacements the opposite arm admits either all 49 input pairs or none; none of the 10 foldable cases transports a nonconstant function of those inputs into the right six-bit readout. Another 144 symmetric short-cap choices fail to transport both parity tests with their full domain. At even widths every fold is isolated under adjacent rank swaps; an exact union of partial-order extension families can require at least $2^{n/4}$ terms. [Representation lower bound](problems/09-map-folding/poset-cover.md) Exact readout grammars of fixed fan-out and rule rank also require exponential size on a multiple-pass family. [Grammar bound](problems/09-map-folding/readout-grammars.md) Recognition becomes NP-complete with one extra permutation matching column comparisons across the midpoint on a fixed MV pattern for each constructed width; compiling those equalities into creases remains open. Lean verifies counterexamples to the common-middle-order strip test and its strengthening by pairwise order propagation. [Argument, code and formal verification](problems/09-map-folding/)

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

**Finite result.** No binary aperiodic Golay pair exists at length 106, 116, 122, 130, 136, 146 or 148. All lengths through 163 are classified. [Proof](problems/10-golay-pairs/paper.pdf) · [Reproducible searches](problems/10-golay-pairs/). Lean checked all 18,854 archived length-136 sign exclusions in both orders. [Formal scope](problems/10-golay-pairs/lean/length136-verification.md). At every odd prime divisor of a smallest outside-family length, both reduced and compressed filter degrees are at least ten, and both filters have at least five nonzero terms. The [quaternary rank bound](problems/10-golay-pairs/quaternary-rank.md) strengthens the minimum to six away from five. The [six-term classification](problems/10-golay-pairs/six-tap-primes.md) raises it to seven outside the primes 5, 13 and 17, including at 41. [Companion proof](problems/10-golay-pairs/filter-descent.pdf) · [Exact filter search](problems/10-golay-pairs/global_filters.md). The complete length-146 computation covered 34,092,088,321 fold classes and rejected 144 ordered sign cases. Lean checked each archived sign case in both orders. [Length-146 kernel receipt](problems/10-golay-pairs/certificates/146-kernel-receipt.json) · [Length-146 receipt](problems/10-golay-pairs/certificates/146-run.json). The next unsettled candidate is 164. The general length question remains open. Products from [seven listed ternary seeds](problems/10-golay-pairs/weight13-product.md) descend by 26. Lean verifies the [field-thirteen ternary recurrence](problems/10-golay-pairs/ternary-trinomials.md). The [signed affine symmetry theorem](problems/10-golay-pairs/odd-affine-symmetry.md) applies at every odd half-length greater than one.

**Source:** [Cited Golay-pair paper](https://arxiv.org/abs/1602.03722).

<a id="m11"></a>

### 11. Smooth nonorientable four-genus of 11n36

**Result folder:** `problems/11-knot-11n36`.

**Question.** Is the smooth nonorientable four-genus of knot $11n36$ equal to 1 or 2?

**Progress.** A band to 19nh_000055346 is certified up to mirror by an exact knot-complement calculation. The smooth genus remains open. [Construction and cap tests](problems/11-knot-11n36/caps/level-search.md).

**Resolution.** Construct a smooth properly embedded Möbius band in $B^4$ whose boundary is that knot, or prove that none exists. Preserve the smooth category and the source's knot identification. A topological surface without the required smoothness, or a search exhausting only a selected family of band moves, does not establish the requested result.

**Source:** [Cited knot-genus paper](https://arxiv.org/html/2611.04243v1).

<a id="m12"></a>

### 12. LOCC discrimination of three maximally entangled states

**Result folder:** `problems/12-locc-triples`.

**Question.** Is every triple of mutually orthogonal maximally entangled pure states in $\mathbb C^4\otimes\mathbb C^4$ perfectly distinguishable from one copy by unrestricted two-way LOCC, without additional shared entanglement?

**Resolution and convention.** A universal protocol or a rigorous counterexample must address arbitrary triples and exact discrimination. The cited paper describes full operational LOCC but does not specify a finite-round, infinite-round or topological-closure convention. The final theorem must make its round and limiting scope explicit. An impossibility result for a restricted number of rounds cannot silently become impossibility for full LOCC. One-way, generalized-Bell-only, PPT, separable and asymptotic results are not interchangeable with the target.

**Resolution (3 December 2026).** Yes. Every orthogonal triple of maximally entangled ququart states admits an exact one-copy protocol using at most three classical messages without extra shared entanglement. A real two-by-two matrix argument chooses a successful first split whenever the one-way construction does not apply. Compactness of a fixed finite measurement tree includes all exceptional inputs. The universal optimum between two and three messages is open. [Paper](problems/12-locc-triples/paper/main.pdf) · [LaTeX](problems/12-locc-triples/paper/main.tex) · [Reproduction and Lean coverage](problems/12-locc-triples/verification.md) · [Earlier reductions](problems/12-locc-triples/#earlier-reductions-and-examples)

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

**Partial result (29 November 2026).** The [entry 14 report and verified artifacts](problems/14-pallet-loading/) give a polynomial-time algorithm when the short pallet side is less than the sum of the tile sides, an exact algorithm parameterized by normalized height, and a counterexample to independent slice counts. General binary NP membership remains open.

The continued investigation proves an [exponential lower bound for flat block and waste lists](problems/14-pallet-loading/separated-vacancies.md), gives short recursive witnesses on that family, and establishes a [conditional barrier to reductions with polynomial tile counts](problems/14-pallet-loading/normalization.md). The unrestricted classification remains open.

A subsequent [width-period theorem](problems/14-pallet-loading/phase-peeling.md) gives NP certificates for polynomial normalized short side, independently of the long side. The [fractional gap](problems/14-pallet-loading/fractional-gap.md) and [succinct verification results](problems/14-pallet-loading/succinct-verification.md) test alternative approaches to the unrestricted question. A [boundary-word theorem and verified surface](problems/14-pallet-loading/tile-group.md) distinguish the exact positive equation from its group and stable relaxations.

**Source:** [TOPP 55](https://topp.openproblem.net/p55).

<a id="m15"></a>

### 15. Two generators preserving group exponent

**Result folder:** `problems/15-two-generator-exponent`.

**Question.** Does every finite group $G$ contain a subgroup generated by at most two elements with exponent equal to $\exp(G)$, as asked in Kourovka 20.49?

**Scope and resolution.** The target includes all finite groups, not only solvable groups. Exponent is the least common multiple of element orders, not group order. A counterexample must establish that every subgroup generated by at most two elements has smaller exponent; otherwise a universal proof resolves the question.

**Resolution.** [A finite group of exponent 240 has no two-generated subgroup of exponent 240](problems/15-two-generator-exponent/paper.pdf). A finite class-two 2-kernel separates a lift of order sixteen from every bad lift. All full-exponent subgroups map onto a three-generator affine quotient. [LaTeX](problems/15-two-generator-exponent/paper.tex) · [Certificate and exhaustive replay](problems/15-two-generator-exponent/local-test/nonsplit/scaling/fixed-parity/README.md) · [Lean scope](problems/15-two-generator-exponent/lean/README.md). The [earlier lower bound on counterexample order](problems/15-two-generator-exponent/first-order-exclusion.md) remains valid.

**Source:** [Kourovka Notebook, problem 20.49](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/11/21tkt-1.pdf#page=164).

<a id="m16"></a>

### 16. Hamiltonian tetrahedralizations

**Result folder:** `problems/16-hamiltonian-tetrahedralization`.

**Question.** Does every convex three-dimensional polytope admit a tetrahedralization using only its vertices whose face-adjacency dual graph has a Hamiltonian path?

**Definitions and resolution.** There are no Steiner points. Dual vertices represent tetrahedra; two are adjacent when they share a triangular face. The target is a path, not necessarily a cycle. A positive proof must provide or establish existence of an appropriate tetrahedralization for every polytope. A negative example must exclude every allowed tetrahedralization of its polytope, not merely exhibit one unsuitable triangulation.

**Partial result.** [At most two vertices of degree above three](problems/16-hamiltonian-tetrahedralization/simple/two-high.md) suffice, with no bound on their degrees. [Every simple convex 3-polytope](problems/16-hamiltonian-tetrahedralization/simple/) admits a vertex-only Hamiltonian tetrahedralization with any one facet prescribed as an endpoint contact. [Proofs and reproducible certificates](problems/16-hamiltonian-tetrahedralization/) cover every convex 3-polytope through 15 vertices. Through 26 vertices they also cover [one nontriangular facet of arbitrary size](problems/16-hamiltonian-tetrahedralization/specialization/catalogue/) and [quadrilateral facets meeting one vertex](problems/16-hamiltonian-tetrahedralization/specialization/quadrilateral-star.md), with all other facets triangular. A [157-cell Hamiltonian cycle](problems/16-hamiltonian-tetrahedralization/gluing/) works on every realization of the specified 84-vertex obstruction to pulling. An [infinite family](problems/16-hamiltonian-tetrahedralization/gluing/family.md) separates unrestricted cycles from pulling path covers of unbounded size. [Low-degree insertion](problems/16-hamiltonian-tetrahedralization/degree4/low-degree.md) gives constraints on a smallest counterexample and an exact obstruction to changing only two supporting cells. A [vertex truncation rule and line-cover obstruction](problems/16-hamiltonian-tetrahedralization/transversals/) distinguish face-adjacent traversal from straight traversal. [Flip-distance bounds](problems/16-hamiltonian-tetrahedralization/factors/flip-distance.md) give an exact one-flip repair on the 84-vertex integer example and a linear lower bound on a growing family. [Exact distances from tree duals](problems/16-hamiltonian-tetrahedralization/descent/tree.md) also give examples requiring arbitrarily many flips before a two-path cover can improve. A [sparse interior-edge condition](problems/16-hamiltonian-tetrahedralization/descent/interior-edges.md) gives a Hamiltonian cycle for trees of tetrahedral and bipyramidal pieces. [Four-connected examples](problems/16-hamiltonian-tetrahedralization/factors/prime-pulling.md) require unbounded pulling path covers even without separating triangles. An [eight-vertex seam test](problems/16-hamiltonian-tetrahedralization/gluing/seam.md) rules out direct induction with an unrooted path and a cycle. [Capped octahedral chains](problems/16-hamiltonian-tetrahedralization/gluing/octahedral-chain.md) have an exact unbounded minimum number of separating triangles omitted by every Hamiltonian mesh, and a sharp tradeoff with collapsing cells under perturbation. A [266-cell chronological placing path](problems/16-hamiltonian-tetrahedralization/hard-search/placing.md) works on the integer 84-vertex pulling obstruction. [Placing obstructions](problems/16-hamiltonian-tetrahedralization/hard-search/interval.md) exclude every chronological order on 14 vertices and every two-ended prefix extension on 32. The [exact minimum cell count on stacked polytopes](problems/16-hamiltonian-tetrahedralization/descent/minimum-size.md) implies a worst case of 2n−Θ(log n) cells even in this class. An [exact common-apex criterion](problems/16-hamiltonian-tetrahedralization/simple/trails.md) uses a spanning trail through the original facets avoiding that apex. A [346-vertex example](problems/16-hamiltonian-tetrahedralization/simple/two-hit.md) excludes every Hamiltonian mesh covered by two vertices yet admits a regular Hamiltonian cycle. A [2,840-vertex example](problems/16-hamiltonian-tetrahedralization/simple/three-hit.md) similarly rules out every three-vertex hitting set for a Hamiltonian mesh. A [projected disk characterizes all meshes covered by a fixed nonadjacent pair](problems/16-hamiltonian-tetrahedralization/simple/membranes.md) on a simplicial hull. An [exact minimum for every pair of prescribed facets on a planar-rim bipyramid](problems/16-hamiltonian-tetrahedralization/descent/rim-distance.md) and an [all-mesh count for omitted triangular sections](problems/16-hamiltonian-tetrahedralization/descent/section-count.md) quantify the cost of joining pieces. For [triangle-free skeletons](problems/16-hamiltonian-tetrahedralization/simple/girth.md), a Hamiltonian cone exists when [all facets have at least five sides](problems/16-hamiltonian-tetrahedralization/simple/separating-squares.md) or [at most two facets exceed five sides](problems/16-hamiltonian-tetrahedralization/simple/two-large.md). The [algebraic decision program and rational-search bounds](problems/16-hamiltonian-tetrahedralization/specialization/irrational/) cover nonrational labeled order types and include a Hamiltonian inscribed extension of every planar point configuration. The [exact Steiner-point minimum for a prescribed apex](problems/16-hamiltonian-tetrahedralization/simple/steiner-cost.md) is attained by original-edge midpoints, and [positive exterior extensions](problems/16-hamiltonian-tetrahedralization/specialization/extension-hull.md) preserve all original coordinates. Every [general-position hull has a vertex-only mesh with a closed spanning trail](problems/16-hamiltonian-tetrahedralization/factors/collapsible.md) visiting each cell at most twice. A [sharp flip-distance formula](problems/16-hamiltonian-tetrahedralization/factors/patch-family.md) gives $k-3$ for a $21k+2$-vertex family in every realization. The [seven-interior-edge theorem](problems/16-hamiltonian-tetrahedralization/factors/seven-edges.md) excludes simplicial counterexamples admitting a vertex mesh with at most $n+4$ cells on $n$ vertices. The same seven-edge existence bound holds with [one polygonal facet of arbitrary size](problems/16-hamiltonian-tetrahedralization/factors/one-polygon-seven.md). On arbitrary hulls [five interior edges suffice](problems/16-hamiltonian-tetrahedralization/factors/rank5-cell.md), so an $n$-vertex counterexample needs at least $n+3$ cells in every mesh. At six edges [all distributed ranks suffice](problems/16-hamiltonian-tetrahedralization/factors/six-assembly.md); inside the bridgeless case the [block test](problems/16-hamiltonian-tetrahedralization/factors/six-blocks.md) leaves two-connected duals and six possible rank-five-plus-one patterns. On [arbitrary polygonal hulls](problems/16-hamiltonian-tetrahedralization/descent/polygonal-bipyramids.md), a mesh in which no cell contains two interior edges suffices without a size bound. For [one polygonal facet of arbitrary size](problems/16-hamiltonian-tetrahedralization/specialization/single-polygon-cycle.md), a Hamiltonian triangulated boundary suffices and six interior edges guarantee existence. On arbitrary hulls, an [exterior path cover at one facet](problems/16-hamiltonian-tetrahedralization/specialization/mixed-facets.md) suffices. [Pendant-ring deletion and restoration](problems/16-hamiltonian-tetrahedralization/descent/pendant-fan.md) give rank-independent restrictions on a vertex-minimal counterexample. [Three true facets covering the vertices](problems/16-hamiltonian-tetrahedralization/three-bases/) suffice regardless of whether they meet. The boundary-cycle guarantee on simplicial hulls is sharp at six interior edges. The [seven-edge corridor proof](problems/16-hamiltonian-tetrahedralization/factors/seven-corridor.md) excludes every partition across two or more positive-rank chambers. Even when the unique minimum mesh is a cone and Hamiltonicity costs just one more cell, the [cheapest Hamiltonian cone can approach twice the optimum](problems/16-hamiltonian-tetrahedralization/catalogue/pulling-ratio.md). [Cactus duals](problems/16-hamiltonian-tetrahedralization/factors/cactus.md) also give existence without a size bound. The unrestricted question remains open here.

**Source:** [TOPP 29](https://topp.openproblem.net/p29).

<a id="m17"></a>

### 17. Slope number at maximum degree four

**Result folder:** `problems/17-degree-four-slopes`.

**Question.** Is there an absolute constant $C$ such that every finite simple graph of maximum degree at most four has a straight-line drawing using at most $C$ slopes?

**Drawing conventions.** Vertices are distinct; no edge passes through a nonincident vertex; edge crossings are allowed. The bound is universal, but the actual slope set may depend on the graph.

**Resolution.** Prove such a bound, or construct a graph family whose required number of slopes is unbounded. Planar-only drawings or a requirement to use one fixed universal slope set would change the question.

**Partial result (2 December 2026).** A [twelve-vertex 4-regular graph](problems/17-degree-four-slopes/) requires exactly six slopes. The existence of an absolute bound remains open. A [single rational palette suffices at bounded treewidth](problems/17-degree-four-slopes/tree-partitions.md), and [48 slopes suffice for two commuting generators](problems/17-degree-four-slopes/commuting-factors.md). [Polynomial growth and the remaining components](problems/17-degree-four-slopes/growth.md) [High-girth expanding covers with four prescribed directions](problems/17-degree-four-slopes/four-slope-covers.md). [Matching reduction and bounded-size case](problems/17-degree-four-slopes/matching-reduction.md). [Sharp six-incidence terminal bound](problems/17-degree-four-slopes/subcubic-terminals.md) and [14 directions for the permutation chains](problems/17-degree-four-slopes/permutation-redraw.md). [Connected rational five-palette pin](problems/17-degree-four-slopes/five-palette-pin.md). [Six-slope parameter criterion and degree bounds](problems/17-degree-four-slopes/palette-limits.md). [Bipartite quartic example requiring five](problems/17-degree-four-slopes/bipartite-palettes.md). [Twelve vertices are necessary and sufficient to force six slopes](problems/17-degree-four-slopes/eleven-vertices.md). [Fixed-palette path extensions](problems/17-degree-four-slopes/long-paths.md). [Both minimum-order obstructions](problems/17-degree-four-slopes/twelve-vertices.md). [Graphs without admissible quartic splits](problems/17-degree-four-slopes/splitting.md). [A common palette for iterated vertex truncations](problems/17-degree-four-slopes/iterated-truncations.md). [Reduction to K₄-free graphs](problems/17-degree-four-slopes/clique-free.md). [Quartic completion and sparse inputs](problems/17-degree-four-slopes/regular-completion.md). [Reduction to 4-edge-connected quartic components](problems/17-degree-four-slopes/four-edge-connected.md). [Simultaneous K₄-free and 4-edge-connected reduction](problems/17-degree-four-slopes/combined-reduction.md). [Fixed-position inverse splits](problems/17-degree-four-slopes/fixed-splits.md). [Linear vertex movement in general position](problems/17-degree-four-slopes/general-position-splits.md). [Terminal rigidity and its full range on 17 slopes](problems/17-degree-four-slopes/generic-terminals.md). [Sixteen slopes for terminal matchings of span at least four](problems/17-degree-four-slopes/permutation-redraw.md#sixteen-slopes-for-a-matching-with-consecutive-endpoints). [Product obstruction with a common 12-slope drawing](problems/17-degree-four-slopes/permutation-redraw.md#a-limit-on-the-cartesian-product-method). [Three- and four-port gluing](problems/17-degree-four-slopes/port-gluing.md).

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

**Current question.** Can the two external estimates in the [revised paper](problems/22-multi-unit-prophet-inequality/horizon-comparison/comparison.pdf) be proved inside Lean or replaced by a uniform comparison? [The ordered rule](problems/22-multi-unit-prophet-inequality/horizon-comparison/order.md) uses more information about the optimal policy. Its price still needs an upper bound. [Section 8](problems/22-multi-unit-prophet-inequality/horizon-comparison/comparison.pdf#page=17) rules out a family of shortcuts by proving a reversal for independently optimized laws with gaps in their tail odds. See the [verification record](problems/22-multi-unit-prophet-inequality/horizon-comparison/review.md#what-would-close-the-formal-gap) before extending any numerical checks.

**1 January 2027.** The [kernel checks](problems/22-multi-unit-prophet-inequality/horizon-comparison/review.md) passed for the article input and the separate formal reduction. The [clock argument](problems/22-multi-unit-prophet-inequality/horizon-comparison/clock.md) uses a single finite time grid for many pass budgets. The [endpoint proof](problems/22-multi-unit-prophet-inequality/horizon-comparison/capacities.md) lets one table cover a whole interval of selection budgets. The [numerical example](problems/22-multi-unit-prophet-inequality/horizon-comparison/credit.md) still needs its local table checked. This work leaves the formal count at 11,296,390.

**31 December 2026.** The [consolidated paper](problems/22-multi-unit-prophet-inequality/horizon-comparison/comparison.pdf) gives a computer-assisted proof of strict decrease and the $1/400$ bound. The [current formal reduction](problems/22-multi-unit-prophet-inequality/horizon-comparison/anc/Row18.lean) covers all capacities at 18 passes and leaves 11,296,390 pairs for weak and strict decrease. Two cost estimates still require external computations. The [correction](problems/22-multi-unit-prophet-inequality/horizon-comparison/correction.md) repairs the second rectangle implementation and records 323 changed results. Use the [new archive](problems/22-multi-unit-prophet-inequality/horizon-comparison/arxiv.tar.gz) for replay. The dated entries below retain their historical scope. [Verification](problems/22-multi-unit-prophet-inequality/horizon-comparison/review.md) · [One corner suffices for a tail estimate](problems/22-multi-unit-prophet-inequality/horizon-comparison/corners.md) · [A signed comparison](problems/22-multi-unit-prophet-inequality/horizon-comparison/paths.md)

**27 December 2026.** The [Poisson binomial comparison](problems/22-multi-unit-prophet-inequality/adaptive-mesh/mesh.pdf) proves strict decrease in Lean at every horizon for $k\ge1500$ with coefficient $1/10\,000$. It removes 1,422,253 pairs from the earlier reduction. The remaining 11,321,285 pairs are covered by the two exact computations outside Lean. Section 2 gives a four- versus five-draw example with two choices. Section 9 explains where the interpolated bound fails. [Lean](problems/22-multi-unit-prophet-inequality/adaptive-mesh/anc/Check.lean) · [LaTeX](problems/22-multi-unit-prophet-inequality/adaptive-mesh/mesh.tex) · [Source archive](problems/22-multi-unit-prophet-inequality/adaptive-mesh/arxiv.tar.gz) · [Verification](problems/22-multi-unit-prophet-inequality/adaptive-mesh/review.md)

**27 December 2026.** The [finite support and uniform lists paper](problems/22-multi-unit-prophet-inequality/list-length/list.pdf) proves matching orders for the number of values and the length of an equiprobable list witnessing a strict comparison. At fixed $k$ the least support has order $n$, and the least list length has order $n^2$ for $k\ge2$. For one choice it is asymptotic to $\beta_1 n^3$. With the horizon fixed, the restricted infimum decreases strictly from length two for one choice and has arbitrarily late strict local minima for $2\le k<n$. [Lean](problems/22-multi-unit-prophet-inequality/list-length/anc/Check.lean) · [LaTeX](problems/22-multi-unit-prophet-inequality/list-length/list.tex) · [Source archive](problems/22-multi-unit-prophet-inequality/list-length/arxiv.tar.gz) · [Verification](problems/22-multi-unit-prophet-inequality/list-length/review.md)

**27 December 2026.** The [finite-witness paper](problems/22-multi-unit-prophet-inequality/bounded-witnesses/height.pdf) bounds the rewards of an ordinary law with ratio below the preceding horizon's infimum. For fixed $k$ the critical cap relative to the mean has order $n^{1+2/k}$. At two choices the limiting constant on the quadratic scale is explicit. Two linear programs construct certificates with polynomially bounded integer rewards for all pairs. [Two-sided certificates](problems/22-multi-unit-prophet-inequality/bounded-witnesses/verified/witness.txt) give 41 critical caps to within $10^{-20}$. [LaTeX](problems/22-multi-unit-prophet-inequality/bounded-witnesses/height.tex) · [Source archive](problems/22-multi-unit-prophet-inequality/bounded-witnesses/arxiv.tar.gz) · [Verification](problems/22-multi-unit-prophet-inequality/bounded-witnesses/review.md)

**26 December 2026.** The [stability and deletion paper](problems/22-multi-unit-prophet-inequality/adjacent-optimizers/turn.pdf) proves uniqueness of the optimal two-choice edge flow for every horizon. It locates the first failure of deletion between exact optima at 42 draws. The sharp ratio still decreases at that pair. [LaTeX](problems/22-multi-unit-prophet-inequality/adjacent-optimizers/turn.tex) · [Source archive](problems/22-multi-unit-prophet-inequality/adjacent-optimizers/arxiv.tar.gz) · [Verification](problems/22-multi-unit-prophet-inequality/adjacent-optimizers/review.md)

**26 December 2026.** The [rejection-rank coupling](problems/22-multi-unit-prophet-inequality/rejection-rank/rank.pdf) deletes one rejection while retaining all $k$ selections. It gives a sharp asymptotic for the mean variation of the conditional rank law. For five selections in twenty-nine draws it separates three minimum distances under different restrictions on the kernel. [LaTeX](problems/22-multi-unit-prophet-inequality/rejection-rank/rank.tex) · [Source archive](problems/22-multi-unit-prophet-inequality/rejection-rank/arxiv.tar.gz) · [Verification](problems/22-multi-unit-prophet-inequality/rejection-rank/review.md)

**24 December 2026.** A [signed Gaussian correction](problems/22-multi-unit-prophet-inequality/skew-correction/skew.pdf) proves strict decrease for $D^2=kM/N\ge625$. Together with the earlier estimates it gives a Lean proof for every capacity from 24,245 draws. The new finite reduction has 12,743,538 pairs. [LaTeX](problems/22-multi-unit-prophet-inequality/skew-correction/skew.tex) · [Source archive](problems/22-multi-unit-prophet-inequality/skew-correction/arxiv.tar.gz) · [Verification](problems/22-multi-unit-prophet-inequality/skew-correction/review.md)

**21 December 2026.** [Rescaling the deletion bound](problems/22-multi-unit-prophet-inequality/rescaling/rescale.pdf) extends the Lean comparison to all capacities from a longer horizon of 58,616. The proof reuses 26 splines, with an explicit change to the price of selection odds. It removes 228,572,088 pairs from the previous formal reduction. [LaTeX](problems/22-multi-unit-prophet-inequality/rescaling/rescale.tex) · [Source archive](problems/22-multi-unit-prophet-inequality/rescaling/arxiv.tar.gz) · [Verification](problems/22-multi-unit-prophet-inequality/rescaling/review.md)

**21 December 2026.** The [cutoff thresholds](problems/22-multi-unit-prophet-inequality/cutoff-transitions/cutoffs.pdf) determine when the calibrated cutoff with two selections suffices for the adjacent comparison. A geometric approximation controls the error from a finite selection budget. The [formal portion](problems/22-multi-unit-prophet-inequality/cutoff-transitions/review.md) includes all comparisons with at most 17 rejections and the first two-choice obstructions. [LaTeX](problems/22-multi-unit-prophet-inequality/cutoff-transitions/cutoffs.tex) · [Source archive](problems/22-multi-unit-prophet-inequality/cutoff-transitions/arxiv.tar.gz)

**21 December 2026.** The [Lean supplement](problems/22-multi-unit-prophet-inequality/monotonicity/lean/MARGINS.md) verifies the finite reduction in [Section 9 of the uniform lower bound](problems/22-multi-unit-prophet-inequality/uniform-lower-bound/reach.pdf). It compares the reported costs with the allowance and proves the consequences of an error for the original infima. The two general cost computations remain outside Lean.

**20 December 2026.** The [cutoff envelope](problems/22-multi-unit-prophet-inequality/cutoff-envelope/lines.pdf) retains both integer budgets in an affine recursion. The [Lean proof](problems/22-multi-unit-prophet-inequality/cutoff-envelope/anc/Check.lean) connects the charged recursion to the two infima. A centered compound Poisson law gives the uniform asymptotic profile without charges. A finite example exceeds its limiting maximum. [LaTeX](problems/22-multi-unit-prophet-inequality/cutoff-envelope/lines.tex) · [Source archive](problems/22-multi-unit-prophet-inequality/cutoff-envelope/arxiv.tar.gz) · [Verification](problems/22-multi-unit-prophet-inequality/cutoff-envelope/review.md)

**20 December 2026.** The [multiplier comparison](problems/22-multi-unit-prophet-inequality/independent-multipliers/split.pdf) optimizes the split at a common history. It measures the price of a failed layer comparison, identifies all possible limits under exact coverage and separates the optimized cost from the sharp adjacent asymptotic. [Lean application](problems/22-multi-unit-prophet-inequality/independent-multipliers/anc/Check.lean) · [LaTeX](problems/22-multi-unit-prophet-inequality/independent-multipliers/split.tex) · [Source archive](problems/22-multi-unit-prophet-inequality/independent-multipliers/arxiv.tar.gz) · [Verification](problems/22-multi-unit-prophet-inequality/independent-multipliers/review.md)

**20 December 2026.** The [cutoff paper](problems/22-multi-unit-prophet-inequality/cutoff-constraints/gate.pdf) determines the sharp limiting cost of deleting one observation with both budgets fixed at their original values. The cutoff alone is insufficient in a two-choice example. A quadratic constraint gives the same leading coefficient at every relative growth rate of two diverging budgets. Full calibration yields a strictly smaller cost. [Finite Lean theorem](problems/22-multi-unit-prophet-inequality/cutoff-constraints/anc/Check.lean) · [LaTeX](problems/22-multi-unit-prophet-inequality/cutoff-constraints/gate.tex) · [Source archive](problems/22-multi-unit-prophet-inequality/cutoff-constraints/arxiv.tar.gz) · [Verification](problems/22-multi-unit-prophet-inequality/cutoff-constraints/review.md)

**20 December 2026.** The [uniform lower bound](problems/22-multi-unit-prophet-inequality/uniform-lower-bound/reach.pdf) gives a drop greater than $\sqrt{k/((n+1)(n+1-k))}/(400n)$ at every adjacent pair. Its two-choice proof pays for both interior decisions and the forced suffix with one convex function. At $k=5$, $n=21$, an uncharged upper bound fails the sufficient test. Both the obstruction and the charged repair have independent integer calculations. [Formal scope](problems/22-multi-unit-prophet-inequality/uniform-lower-bound/review.md) · [LaTeX](problems/22-multi-unit-prophet-inequality/uniform-lower-bound/reach.tex) · [Archive](problems/22-multi-unit-prophet-inequality/uniform-lower-bound/arxiv.tar.gz)

**20 December 2026.** The [long-horizon comparison](problems/22-multi-unit-prophet-inequality/long-horizons/time.pdf) proves strict decrease with constant $1/500$ for every selection budget and $n+1\ge130000$. Charging a power of the odds and controlling changes in the time derivative give a calculation on thirty intervals of capacities. The [direct Lean application](problems/22-multi-unit-prophet-inequality/long-horizons/anc/Check.lean) includes both versions of the policy model. The finite equivalence concerns the remaining formal coverage. The all-horizon mathematical comparison already includes those pairs. [LaTeX](problems/22-multi-unit-prophet-inequality/long-horizons/time.tex) · [Source archive](problems/22-multi-unit-prophet-inequality/long-horizons/arxiv.tar.gz) · [Verification](problems/22-multi-unit-prophet-inequality/long-horizons/review.md)

**19 December 2026.** In the [additive comparison](problems/22-multi-unit-prophet-inequality/additive-comparison/additive.pdf), let $A$ be the largest additive gap for rewards in $[0,1]$, $C=k(1-v_{k,n})$ and $b=(n-k)/n$. The paper proves $0\le C-A=O(b)$ and determines the limit of $(C-A)/b$ when both budgets grow. It also gives the leading term of each additive step. The [formal application](problems/22-multi-unit-prophet-inequality/additive-comparison/anc/Check.lean) identifies the bounded support function with a virtual minimum and characterizes the unrestricted ratio by its zero set. [LaTeX](problems/22-multi-unit-prophet-inequality/additive-comparison/additive.tex) · [Source archive](problems/22-multi-unit-prophet-inequality/additive-comparison/arxiv.tar.gz) · [Verification](problems/22-multi-unit-prophet-inequality/additive-comparison/review.md)

**19 December 2026.** The [deletion cost paper](problems/22-multi-unit-prophet-inequality/deletion-polynomials/coins.pdf) proves a sharp expansion for the largest possible cost over all finite selection budgets. The normalized adjacent decrease exceeds $0.00124$ for $k\ge9(N-k)$ and $0.002$ for $k\ge10(N-k)$. A [finite polynomial proof in Lean](problems/22-multi-unit-prophet-inequality/deletion-polynomials/anc/Check.lean) extends the verified range. The [one-choice paper](problems/22-multi-unit-prophet-inequality/one-choice-kernel/one.pdf) now discusses the overlap with Li's expansion. [LaTeX](problems/22-multi-unit-prophet-inequality/deletion-polynomials/coins.tex) · [Source archive](problems/22-multi-unit-prophet-inequality/deletion-polynomials/arxiv.tar.gz) · [Verification](problems/22-multi-unit-prophet-inequality/deletion-polynomials/review.md)

**17 December 2026.** The [sharp adjacent asymptotic](problems/22-multi-unit-prophet-inequality/sharp-differences/point.pdf) proves that $(N-k)(N-1)(v_{k,N-1}-v_{k,N})/D_{k,N}$ tends to $\kappa/2$ when $k$ and $N-k$ both grow. It applies without a bound on their ratio. The [Lean application](problems/22-multi-unit-prophet-inequality/sharp-differences/anc/Check.lean) covers the finite comparisons. [LaTeX](problems/22-multi-unit-prophet-inequality/sharp-differences/point.tex) · [Source archive](problems/22-multi-unit-prophet-inequality/sharp-differences/arxiv.tar.gz) · [Verification](problems/22-multi-unit-prophet-inequality/sharp-differences/review.md)

**17 December 2026.** The [uniform estimates](problems/22-multi-unit-prophet-inequality/uniform-differences/bounds.pdf) determine the order of every adjacent difference in both parameters. The [upper estimate](problems/22-multi-unit-prophet-inequality/uniform-differences/anc/Check.lean) holds in Lean for every capacity and horizon. A separate stopped-martingale argument gives an asymptotic upper coefficient of $1/\sqrt{2\pi}$ when both budgets grow. [LaTeX](problems/22-multi-unit-prophet-inequality/uniform-differences/bounds.tex) · [Source archive](problems/22-multi-unit-prophet-inequality/uniform-differences/arxiv.tar.gz) · [Verification](problems/22-multi-unit-prophet-inequality/uniform-differences/review.md)

**17 December 2026.** The [two-choice difference theorem](problems/22-multi-unit-prophet-inequality/adjacent-differences/differences.pdf) identifies the pointwise limit of the normalized adjacent differences and gives $0.8371400888\le\beta_2<0.8371400896$. The normalized differences have a strict local maximum at 6 and a strict local minimum at 8. [LaTeX](problems/22-multi-unit-prophet-inequality/adjacent-differences/differences.tex) · [Source archive](problems/22-multi-unit-prophet-inequality/adjacent-differences/arxiv.tar.gz) · [Verification](problems/22-multi-unit-prophet-inequality/adjacent-differences/review.md)

**17 December 2026.** The [extremal laws paper](problems/22-multi-unit-prophet-inequality/reward-profiles/profiles.pdf) identifies the normalized upper quantiles of every sequence attaining the leading loss. The sharp scaled loss for three values is $0.132447139880686\ldots$. For at most $s$ values the limiting loss falls short of the unrestricted constant by an amount asymptotic to $K/s^2$ with $K>0$. [LaTeX](problems/22-multi-unit-prophet-inequality/reward-profiles/profiles.tex) · [Source archive](problems/22-multi-unit-prophet-inequality/reward-profiles/arxiv.tar.gz) · [Verification](problems/22-multi-unit-prophet-inequality/reward-profiles/review.md)

**17 December 2026.** The [large-capacity loss](problems/22-multi-unit-prophet-inequality/gaussian-limit/limit.pdf) satisfies $k(1-v_{k,N})=\kappa D+O(\sqrt D)$ uniformly for $D=\sqrt{k(N-k)/N}$. The paper proves uniqueness in a Brownian control problem and gives exact certificates for $0.15535<\kappa<0.1575$. The [Lean application](problems/22-multi-unit-prophet-inequality/gaussian-limit/anc/Check.lean) proves the comparison with a finite optimization on binary trees. [LaTeX](problems/22-multi-unit-prophet-inequality/gaussian-limit/limit.tex) · [Source archive](problems/22-multi-unit-prophet-inequality/gaussian-limit/arxiv.tar.gz) · [Verification](problems/22-multi-unit-prophet-inequality/gaussian-limit/review.md)

**16 December 2026.** A [comparison of individual laws](problems/22-multi-unit-prophet-inequality/individual-laws/transport.pdf) rules out a class of transformations based on matching the expected top-$k$ sum for every input. The [formal application](problems/22-multi-unit-prophet-inequality/individual-laws/anc/Check.lean) gives a three-point input and a strict reversal for every eligible output, including a three-point output, for all $1\le k<n<N$. A second transformation has a sign transition near capacity in a specified family. These statements concern individual laws. [LaTeX](problems/22-multi-unit-prophet-inequality/individual-laws/transport.tex) · [Source archive](problems/22-multi-unit-prophet-inequality/individual-laws/arxiv.tar.gz) · [Verification](problems/22-multi-unit-prophet-inequality/individual-laws/review.md)

**16 December 2026.** For every $T\ge4$, the [four-choice bound](problems/22-multi-unit-prophet-inequality/four-choice-kernel/four.pdf) gives $T(T-3)(v_{4,T}-v_{4,T+1})>1/50$. Its [Lean proof](problems/22-multi-unit-prophet-inequality/monotonicity/lean/Prophet58/QuartComplete.lean) includes the stronger coefficient $1/16$ through $T=118$ and a lower bound above the limit. [LaTeX](problems/22-multi-unit-prophet-inequality/four-choice-kernel/four.tex) · [Source archive](problems/22-multi-unit-prophet-inequality/four-choice-kernel/arxiv.tar.gz) · [Verification](problems/22-multi-unit-prophet-inequality/four-choice-kernel/review.md)

**15 December 2026.** For $M=T+1-k$ and $D^2=kM/(T+1)\ge2500$, a [fourth-moment estimate](problems/22-multi-unit-prophet-inequality/gaussian-comparison/heat.pdf) gives $MT(v_{k,T}-v_{k,T+1})>0.0069D-0.32\ge D/2000$. The [Lean proof](problems/22-multi-unit-prophet-inequality/monotonicity/lean/Prophet58/HeatComplete.lean) also bounds the correction above the limiting value. [LaTeX](problems/22-multi-unit-prophet-inequality/gaussian-comparison/heat.tex) · [Source archive](problems/22-multi-unit-prophet-inequality/gaussian-comparison/arxiv.tar.gz) · [Verification](problems/22-multi-unit-prophet-inequality/gaussian-comparison/review.md)

**15 December 2026.** The [affine comparison](problems/22-multi-unit-prophet-inequality/affine-bounds/affine.pdf) proves a larger adjacent gap for $k\le T<k+12$ at every capacity. The coefficient is $1/400$ in the normalization of the stopped-moment bound. The [Lean proof](problems/22-multi-unit-prophet-inequality/monotonicity/lean/Prophet58/AffineComplete.lean) includes every integer test and the sum of the bounds on any subinterval of the twelve steps. [LaTeX](problems/22-multi-unit-prophet-inequality/affine-bounds/affine.tex) · [Source archive](problems/22-multi-unit-prophet-inequality/affine-bounds/arxiv.tar.gz) · [Verification](problems/22-multi-unit-prophet-inequality/affine-bounds/review.md)

**15 December 2026.** The [stopped-moment bound](problems/22-multi-unit-prophet-inequality/stopped-moment/moment.pdf) improves the uniform coefficient from $1/1000$ to $23/20000$. More precisely,
$$
v_{k,T}-v_{k,T+1}>\frac{23}{20000T}\sqrt{\frac{k}{(T+1)(T+1-k)}}\qquad(1\le k\le T).
$$
The [new Lean theorems](problems/22-multi-unit-prophet-inequality/stopped-moment/anc/Check.lean) verify the loss at the longer infimum and a dual transfer simultaneously for every shorter law. The unrestricted comparison uses both this loss and the earlier computer-assisted deletion-cost estimates. [LaTeX](problems/22-multi-unit-prophet-inequality/stopped-moment/moment.tex) · [Source package](problems/22-multi-unit-prophet-inequality/stopped-moment/arxiv.tar.gz) · [Verification](problems/22-multi-unit-prophet-inequality/stopped-moment/review.md)

**14 December 2026.** The [all-horizon theorem](problems/22-multi-unit-prophet-inequality/monotonicity/monotonicity.pdf) proves $v_{k,T}-v_{k,T+1}\ge\sqrt{k/((T+1)(T+1-k))}/(1000T)$ for every $1\le k\le T$. The infimum over horizons equals the limit for each capacity. The proof combines a history-dependent deletion with a stopped entropy inequality and exact integer calculations. [LaTeX](problems/22-multi-unit-prophet-inequality/monotonicity/monotonicity.tex) · [Reproduction](problems/22-multi-unit-prophet-inequality/monotonicity/) · [Review](problems/22-multi-unit-prophet-inequality/monotonicity/review.md) · [Lean scope](problems/22-multi-unit-prophet-inequality/monotonicity/lean/)

For one choice, the [paper](problems/22-multi-unit-prophet-inequality/one-choice-kernel/one.pdf) and [complete Lean proof of Theorem 1.1](problems/22-multi-unit-prophet-inequality/monotonicity/lean/Prophet58/MeshComplete.lean) give $v_{1,T}-v_{1,T+1}>1/(100T^2)$ and $v_{1,T}>\beta_1+1/(100T)$ for all $T\ge1$. A separate analytic argument in the paper shows $T^2(v_{1,T}-v_{1,T+1})\to d$ with $0.243548<d<0.243549$. [Source and checks](problems/22-multi-unit-prophet-inequality/one-choice-kernel/) · [Verification](problems/22-multi-unit-prophet-inequality/one-choice-kernel/review.md)

For two choices, the [complete Lean proof](problems/22-multi-unit-prophet-inequality/monotonicity/lean/Prophet58/PairComplete.lean) gives a drop greater than $1/(500T(T-1))$ at every $T\ge2$ and a gap greater than $1/(500(T-1))$ above the limit. [Preprint](problems/22-multi-unit-prophet-inequality/two-choice-kernel/two.pdf) · [Exact certificates and standalone Lean project](problems/22-multi-unit-prophet-inequality/two-choice-kernel/) · [Verification](problems/22-multi-unit-prophet-inequality/two-choice-kernel/review.md)

For three choices, the [new proof](problems/22-multi-unit-prophet-inequality/three-choice-kernel/three.pdf) gives $v_{3,T}-v_{3,T+1}>1/(100T(T-2))$ for every $T\ge3$. For $3\le T\le214$ the coefficient can be increased to $1/8$. The [Lean proof](problems/22-multi-unit-prophet-inequality/monotonicity/lean/Prophet58/TrioComplete.lean) includes both finite enclosures and a bilinear bound for all longer horizons. [LaTeX and checks](problems/22-multi-unit-prophet-inequality/three-choice-kernel/) · [Verification](problems/22-multi-unit-prophet-inequality/three-choice-kernel/review.md)

Let $M=T+1-k$ and $D=\sqrt{kM/(T+1)}$. For $D\ge10^4$ the [large-budget theorem](problems/22-multi-unit-prophet-inequality/large-budgets/bulk.pdf) gives $MT(v_{k,T}-v_{k,T+1})/D>0.0071-14.6/D>1/200$. Its [Lean proof](problems/22-multi-unit-prophet-inequality/monotonicity/lean/Prophet58/BulkComplete.lean) covers all relative sizes of the two budgets in this range. The paper also gives a lower limit above $0.0115$ when both budgets diverge. [Source and replays](problems/22-multi-unit-prophet-inequality/large-budgets/) · [Review](problems/22-multi-unit-prophet-inequality/large-budgets/review.md)

A [separate preprint](problems/22-multi-unit-prophet-inequality/early-steps/early.pdf) proves stronger inequalities for the first three increments at every capacity. [The Lean theorem](problems/22-multi-unit-prophet-inequality/monotonicity/lean/Prophet58/Early.lean) proves all three bounds in the product-law model without using the numerical output tables. [LaTeX and checks](problems/22-multi-unit-prophet-inequality/early-steps/) · [Verification](problems/22-multi-unit-prophet-inequality/early-steps/review.md)

The [layer-matching classification](problems/22-multi-unit-prophet-inequality/layer-matching/layers.pdf) determines when the online reward weakly decreases for every law after preserving every expected prophet count. For $1\le k\le n<N$ this holds exactly when $n=k$, or $k=1$ and $n\mid N$. A three-point law gives a strict reversal for each other triple. [Exact calculations](problems/22-multi-unit-prophet-inequality/layer-matching/) · [Formal statements](problems/22-multi-unit-prophet-inequality/layer-matching/formal/) · [Verification](problems/22-multi-unit-prophet-inequality/layer-matching/review.md)

The [finite threshold-duality theorem](problems/22-multi-unit-prophet-inequality/threshold-duality/duality.pdf) constructs a policy attaining the exact same fraction of the prophet on every quantile layer. It gives a separate proof of the label assignment used in the comparison. [Source and checks](problems/22-multi-unit-prophet-inequality/threshold-duality/) · [Status and prior work](problems/22-multi-unit-prophet-inequality/status.md)

#### Earlier results

**12 December 2026.** The [four-choice theorem](problems/22-multi-unit-prophet-inequality/four-choice/) gives $v_{4,T}-v_{4,T+1}\ge1/(200(T+1)^2)$ for every $T\ge4$. A signed conditional probability calculation and a first-order correction to a continuous policy cover every longer horizon at least 1,800. Integer bounds on the two infima settle the earlier pairs. [Preprint](problems/22-multi-unit-prophet-inequality/four-choice/four.pdf) · [LaTeX](problems/22-multi-unit-prophet-inequality/four-choice/four.tex) · [Verification](problems/22-multi-unit-prophet-inequality/four-choice/review.md)

**12 December 2026.** For every $T\ge3$, the [three-choice theorem](problems/22-multi-unit-prophet-inequality/three-choice/) gives $v_{3,T}-v_{3,T+1}\ge1/(200(T+1)^2)$. The infimum over horizons therefore equals the limit. A uniform estimate applies for $T+1\ge9000$, with integer bounds on both infima covering the earlier range. [Preprint](problems/22-multi-unit-prophet-inequality/three-choice/three.pdf) · [LaTeX](problems/22-multi-unit-prophet-inequality/three-choice/three.tex) · [Verification](problems/22-multi-unit-prophet-inequality/three-choice/review.md)

**12 December 2026.** For $N=T+1$, $m=N-k$ and $D=\sqrt{km/N}$, the [new comparison](problems/22-multi-unit-prophet-inequality/growing-budgets/) proves $\liminf m(N-1)(v_{k,N-1}-v_{k,N})/D\ge1/200$ as both budgets diverge. The bound implies strict decrease beyond an unspecified common cutoff. This argument leaves cases with one budget bounded. [Preprint](problems/22-multi-unit-prophet-inequality/growing-budgets/transfer.pdf) · [LaTeX](problems/22-multi-unit-prophet-inequality/growing-budgets/transfer.tex) · [Verification](problems/22-multi-unit-prophet-inequality/growing-budgets/review.md)

**11 December 2026.** For every $T\ge2$, [the two-choice theorem](problems/22-multi-unit-prophet-inequality/two-choice/) gives a drop of at least $10^{-3}/(T+1)^2$. The discrete comparison applies from $T=14000$ and integer certificates cover every earlier pair. At that stage the remaining cases had capacity at least three. [Preprint](problems/22-multi-unit-prophet-inequality/two-choice/transfer.pdf) · [LaTeX](problems/22-multi-unit-prophet-inequality/two-choice/transfer.tex) · [Verification](problems/22-multi-unit-prophet-inequality/two-choice/review.md)

**Partial result (5 December 2026).** Strict decrease holds for one choice at every horizon and for every capacity [from $k$ through $k+5$ draws](problems/22-multi-unit-prophet-inequality/near-capacity/five-rejections/README.md). All [253 pairs with shorter horizon at most 22](problems/22-multi-unit-prophet-inequality/ordered-cuts/finite-search/horizon22/README.md) are certified. A [branch decomposition](problems/22-multi-unit-prophet-inequality/ordered-cuts/branch-separator.md) confines cross-branch calibration to one path at every horizon. The [full quantile oracle](problems/22-multi-unit-prophet-inequality/quantile-oracle/README.md) tests rational policies without a quantile grid. A [finite concave program](problems/22-multi-unit-prophet-inequality/extremal/beta-potentials/README.md) also certifies two choices from 17 to 18 and 50 to 51 draws, and three choices from 45 to 46 draws. A [policy projection](problems/22-multi-unit-prophet-inequality/extremal/beta-potentials/deletion-window.md) settles the coverage comparison outside a shrinking range of quantiles. [Uniform rejection deletion](problems/22-multi-unit-prophet-inequality/ordered-cuts/deletion-coupling/uniform/README.md) fails for all optimal two-selection policies at four finite horizons. [One rank rule](problems/22-multi-unit-prophet-inequality/ordered-cuts/rank-repair/family/README.md) repairs all four transfers. The [balanced odds transform](problems/22-multi-unit-prophet-inequality/extremal/beta-potentials/odds-transport/asymptotic.md) preserves normalized prophet excess but can raise individual ratios for arbitrarily large horizons. A [uniform finite-horizon bound](problems/22-multi-unit-prophet-inequality/near-capacity/growing-rejections.md) forces order $\sqrt R$ strict decreases among the first $R\le k$ steps. An exact rectangular recursion covers every finite pair. [Asymmetric stability](problems/22-multi-unit-prophet-inequality/extremal/beta-potentials/stability.md) quantifies the adjacent-horizon error incurred by a near optimizer. The [highest body atom](problems/22-multi-unit-prophet-inequality/extremal/top-frequency.md) has probability of order $N^{-2}$ for every fixed capacity. For $k>1$ the [leading mixed-horizon correction](problems/22-multi-unit-prophet-inequality/extremal/beta-potentials/leading-term.md) comes from the uppermost short atom. The [normalized limiting worst-case law](problems/22-multi-unit-prophet-inequality/extremal/uniqueness.md) is unique at every nontrivial horizon and satisfies an exact binomial identity. For one choice, [adaptive rejection deletion couples optimal decision times](problems/22-multi-unit-prophet-inequality/ordered-cuts/deletion-coupling/single-choice/README.md) at every adjacent pair. For every fixed capacity, [uniform deletion covers the highest layers](problems/22-multi-unit-prophet-inequality/extremal/beta-potentials/deletion-positive-layer.md) at sufficiently large horizons. At every nontrivial longer horizon, [deleting one draw at its optimizer](problems/22-multi-unit-prophet-inequality/extremal/beta-potentials/reverse-endpoint/README.md) strictly raises the same-law ratio. A [two-to-three-draw obstruction](problems/22-multi-unit-prophet-inequality/ordered-cuts/root-extension.md) quantifies the loss from retaining a near-optimal conditional dual. [Proofs and certificates](problems/22-multi-unit-prophet-inequality/). A [fixed-call extension](problems/22-multi-unit-prophet-inequality/extremal/atom-transfer/fixed-calls.md) optimizes the next-horizon upper bound over $k$ additional variables. [Random block and thinning bounds](problems/22-multi-unit-prophet-inequality/thinning-variation/README.md) control each adjacent change by $O_k(n^{-2})$ and give total variation of order $k^{-1/2}$. These early results left the general conjecture open.

**Source links:** <https://ordos-problems.github.io/api/problems.json> · <https://arxiv.org/html/2205.00588> · <https://www.evidencepress.org/releases/iid-multiunit-prophet-limits/>

```text
/goal Resolve ORdős Problem 58: is the optimal worst-case k-unit IID prophet ratio nonincreasing in the arrival horizon T for every fixed integer k>=1 and T>=k?

For known IID nonnegative values with finite positive mean, define val(k,T) as the infimum over laws of the ratio of optimal expected irrevocable online reward (at most k selections) to expected sum of the k largest of T draws. Prove val(k,T+1)<=val(k,T) universally or certify a finite violation. Use Jiang–Ma–Zhang's exact finite-horizon characterization, not a particular policy, discretized LP without error bounds, fluid benchmark or asymptotic limit. Investigate adjacent-horizon couplings and certified primal/dual bounds.

Sources: https://ordos-problems.github.io/api/problems.json (ORDOS-058); https://arxiv.org/html/2205.00588; https://www.evidencepress.org/releases/iid-multiunit-prophet-limits/.

Recheck exact novelty before work and publication. Deliver a rigorous argument, reproducible certificates, Lean 4 verification of the exact result where feasible with gaps explicit, and a referenced LaTeX paper/PDF. Respect the research budget; preserve labeled partial progress. Save in nazeeh111/open-mathematics, update its index, commit and push; link verified results from my existing portfolio.
```

<a id="m23"></a>

### 23. Polynomial-time proper learning of decision trees

[Hidden degree backdoors](problems/23-decision-tree-learning/degree-backdoors.pdf). A polynomial-time proper learner for constant residual binary degree and logarithmically many hidden selector variables, a reduction placing arbitrary learning far outside this promise, and the fixed-error satisfaction-tree cost of a one-backdoor SAT family.

[Weighted Hitting Set extraction](problems/23-decision-tree-learning/paper.pdf). A common low-defect weighting gives a short hitting frequency directly from membership queries. A greedy union also extracts a short hitting set from inverse-polynomial individual biases. General learning reduces to instances with vanishing pointwise bias that defeat a growing number of Fourier supports.

[Coordinate pinning](problems/23-decision-tree-learning/coordinate-pinning.pdf). Accurate global restrictions can need exact depth of order $\log^2(s)/e$ and exponential Fourier support. Three coordinated probes recover a shallow tree on the explicit example. A second reduction from general learning requires logarithmic communication at constant error across every balanced cut.

[Average depth and greedy induction](problems/23-decision-tree-learning/average-depth.pdf). A guarded example contradicts the mixed-depth size bound of ICML 2026 Theorem 1.1. Arbitrary precision at inverse-polynomial excess over depth two suffices for unrestricted learning. For excess-to-error ratio $R\ge1$, the learner costs a polynomial times $\exp(O(R\log(R+2)))$. Allowing any fixed positive power of dimension as the ratio already encompasses the full problem by randomized padding.

[Recovering nonlinear routing paths](problems/23-decision-tree-learning/spectral-paths.pdf). A sensitivity set and its Fourier neighbors reveal routing tests under the distinct parity-label and neighborhood hypotheses. Every instance reduces to one with no nearby supported frequency on most inputs after any logarithmic restriction. Learning this promised class remains open.

[Hardness for overlapping witnesses](problems/23-decision-tree-learning/overlapping-search.pdf). Multicolored Clique reduces to finding a high-coverage tree in an explicit cover with a promised short exact search tree. Sampling a short-tree selector would already find a clique. The edge-deletion argument also rules out approximate public simulation of its indexed-parity oracle under the same hypothesis. Section 7 bounds when Boolean queries alone can find an edge that every accurate tree must test.

[Certified cell-search consequence](problems/23-decision-tree-learning/cell-search.pdf). A general Boolean learner would give a polynomial construction of high-coverage, one-sided clause-search trees on explicit hitting partitions with short exact trees. Known exact automatability hardness leaves this promise unresolved. Selecting the first valid position in a fixed order can require superpolynomially many leaves even with a singleton hitting set.

[Tolerant spectral values](problems/23-decision-tree-learning/tolerant-spectrum.pdf). Identical Fourier magnitudes can give approximate tree-size rates 3 and 3.5 per XOR copy, ruling out magnitude-only estimates for the tree-value reduction. The exact YES budget caps the exponent gap obtainable by XOR and parity padding.

[Common-tree projection study](problems/23-decision-tree-learning/diagonal-projections.pdf). A tolerant estimator with any fixed multiplicative leaf-budget slack would suffice for general weakly proper learning. Separate local size verdicts fail even with that slack at constant error.

[Fourier compilation bound](problems/23-decision-tree-learning/fourier-compilation.pdf). Degree and explicit Fourier list length alone cannot bound ordinary tree size polynomially at constant uniform error.

[Verified partial result](problems/23-decision-tree-learning/) · [Paper](problems/23-decision-tree-learning/paper.pdf). The exact frontier for equivariant extensions limits one coding reduction strategy. A [second paper](problems/23-decision-tree-learning/adaptive-greediness.pdf) rules out the early-wide, late-narrow influence schedule at fixed error and bounds pruning polynomially many independent randomized split proposals. Its coded-address comparison separates logarithmic-depth purity lookahead from an exact polynomial-time learner on that family. A related construction defeats lookahead based on the remaining spectral norm. A [joint-query algorithm](problems/23-decision-tree-learning/joint-queries.pdf) learns the hidden-variable family witnessing that bound, with a superpolynomial search on addressing functions. An [address-mask reduction](problems/23-decision-tree-learning/address-mask.pdf) proves that learning with persistent relevance and distinguishable coordinate pairs already suffices for arbitrary targets. The general question remains open.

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

**Partial results (3 December 2026).** In any fixed bit–trit splitting, [at least 25 of the 28 six-site marginals](problems/25-ame-8-6/separable-pairs.md) of a solution must be entangled between their bits and trits. A [normalized tensor](problems/25-ame-8-6/candidate.md) has 28 of 35 perfect complementary cut pairs. Any solution has [bit–trit Schmidt rank at least six](problems/25-ame-8-6/split_purity.md) in every local splitting and requires [at least 1,656 product-basis amplitudes](problems/25-ame-8-6/support.md), with at most 67/72 probability on any 1,296 of them. A different [explicit tensor](problems/25-ame-8-6/bell-exact.md) has purity below $1/800$ on all 70 reductions, with three complementary pairs perfect. A [five-symmetry tensor](problems/25-ame-8-6/five_near.md) has all 70 purities below $1/832$ and none equal to $1/1296$. [Dimension-reduction tests](problems/25-ame-8-6/seven-projection.md) exclude all local orthogonal projections of seven-level AME parents. Any solution has [at most five independent commuting projective product involutions](problems/25-ame-8-6/binary-symmetries.md); [three-site sign interactions](problems/25-ame-8-6/wedge-hadamard.md) cannot produce even one perfect balanced cut. A [rank-six ternary tensor](problems/25-ame-8-6/trit-candidate.md) improves the uniform purity bound to $1/852$ with all balanced ranks full. All [213 tested nine-party parents and three continuous families](problems/25-ame-8-6/nine_catalogue.md) fail under every single-site postselection. [Arbitrary pair fusion](problems/25-ame-8-6/nine_fusion.md) also fails for Kitamura’s parent and all three continuous families. An [unrestricted reconstruction criterion](problems/25-ame-8-6/marginal-compatibility.md) needs 35 five-site projectors and 21 six-site saturation tests. An [explicit pure six-site code](problems/25-ame-8-6/six-words.md) has dimension 27 of the required 36. Each six-site marginal has [trit rank at least 13](problems/25-ame-8-6/six_sector.md) in every bit–trit splitting. A [five-site marginal built from AME(4,6)](problems/25-ame-8-6/flag_extension.md) admits no AME purification. A [seven-party extension test](problems/25-ame-8-6/seed-extension.md) excludes the published seven-site seed. In every product basis the support satisfies [at most three independent ternary parity checks](problems/25-ame-8-6/ternary_bias.md). A [sparse construction test](problems/25-ame-8-6/sparse-fibres.md) excludes additive two-entry components. A [coherence bound](problems/25-ame-8-6/seed-diagonal.md) restricts every possible branch. [Research and verification](problems/25-ame-8-6/).

**Sources:** [Problem statement](https://lefttosolve.com/p/OpenQuantumProblem35.ame_8_6_open) · [Stabilizer and graph-state results](https://arxiv.org/abs/2603.18193v3).

<a id="m26"></a>

### 26. Rational 4×4 matrix multiplication in at most 47 products

**Question.** Can two arbitrary $4\times4$ matrices over $\mathbb Q$ be multiplied by a bilinear algorithm with at most 47 scalar products?

**Scope and resolution.** The required identity is $AB=\sum_{r=1}^{47}\gamma_r\alpha_r(A)\beta_r(B)$ for all rational $A,B$, with rational linear forms $\alpha_r,\beta_r$ and rational output matrices $\gamma_r$. Zero terms are allowed. A construction can be certified by matching all 4096 tensor coefficients. A lower bound must exclude every such rational decomposition.

**Sources:** [Problem statement](https://lefttosolve.com/p/aist-rank-4x4-matrix-multiplication-char0) · [48-product baseline](https://arxiv.org/abs/2506.13242).

**Partial result.** Every sum of up to seven terms of the published rational 48-product scheme has tensor rank equal to its term count. A 47-product scheme can retain at most 42 of the published input-product lines even if every output matrix changes. [Pair-space proof and deformation tests](problems/26-rational-matrix-multiplication/deformation/) · [Six-slot exchange census](problems/26-rational-matrix-multiplication/deformation/cross-slots.md) · [Rectangular embeddings and sharp regrouping counts](problems/26-rational-matrix-multiplication/restriction/regroup.md) The unrestricted 47-product question remains open. [Proof, exact checks, and search records](problems/26-rational-matrix-multiplication/) · [All-input normalization and width-eight census](problems/26-rational-matrix-multiplication/width-eight/)

<a id="m27"></a>

### 27. Alon–Jaeger–Tarsi nowhere-zero vector conjecture

**Question.** For every finite field $F$ with $|F|\ge4$, every dimension $n$ and every invertible $A\in F^{n\times n}$, is there a vector $x\in(F^\times)^n$ such that $Ax\in(F^\times)^n$?

**Scope and resolution.** A counterexample must exhibit an invertible matrix for which every vector with nonzero coordinates has a zero coordinate in its image. A positive answer must cover arbitrary dimensions over every field in the stated range.

**Sources:** [Problem statement](https://lefttosolve.com/p/opg-a-nowhere-zero-point-in-a-linear-mapping) · [Finite-field results](https://arxiv.org/abs/2604.26320) · [August 2026 preprint](https://www.preprints.org/manuscript/202608.1194).

**Partial results.** [Every invertible matrix of order at most fourteen over F₅ has a nowhere-zero point](problems/27-alon-jaeger-tarsi/dimension14/README.md). The [project record](problems/27-alon-jaeger-tarsi/) includes exact certificates, verification scope and the remaining dimension-fifteen case.

<a id="m28"></a>

### 28. Catch-Up optimal draw

**Question.** For every positive integer $N$ with even $N(N+1)/2$, does optimal play in Catch-Up on $\{1,\ldots,N\}$ end in a draw?

**Scope and resolution.** Both scores start at zero. The first player takes exactly one integer and adds it to their score. On each later turn the player takes at least one remaining integer, scoring each in turn until reaching or exceeding the opponent’s score or exhausting the set. The higher final score wins. A proof must give both players a way to avoid a loss. A counterexample requires an admissible $N$ with a certified non-draw minimax outcome.

**Sources:** [Problem statement](https://lefttosolve.com/p/CatchUp.value_of_even_mul_succ_self_div_two) · [Computational reference](https://github.com/Kuberwastaken/c5-k4/blob/main/README.md).

<a id="m29"></a>

### 29. Minimum modulus for unique multiset sums

**Question.** Let $n\ge2$ and let $a_1,\ldots,a_n$ be distinct residues modulo a positive integer $N$. Suppose the only nonnegative integer vector satisfying $\sum_i k_i=n$ and $\sum_i k_i a_i\equiv\sum_i a_i\pmod N$ is $(1,\ldots,1)$. Must $N\ge2^n-2^{\lfloor\log_2 n\rfloor}$?

**Scope and resolution.** Fonollosa’s Conjecture 1 ranges over all sets of residues in a cyclic group. A counterexample requires a set below the bound with uniqueness among all multisets of size $n$, including those with repeated elements.

**Sources:** [Fonollosa, Conjecture 1](https://arxiv.org/abs/2607.08366) · [Reference computations](https://github.com/jarfo/min-modulus) · [Problem statement](https://lefttosolve.com/p/Arxiv.2607.08366.min_modulus).

<a id="m30"></a>

### 30. Latin-square imbalance at orders 1 modulo 3

**Question.** For every $n\ge1$ with $n\equiv1\pmod3$, is there a Latin square $L$ of order $n$ with imbalance $I(L)=4n(n-1)/9$?

**Scope and resolution.** On the symbols $0,\ldots,n-1$, let $p(r,s)$ be the column of symbol $s$ in row $r$. Set $D(r,t)=\sum_s\lvert p(r,s)-p(t,s)\rvert$ and $I(L)=\sum_{r<t}\lvert D(r,t)-n(n+1)/3\rvert$, using ordinary column distances and exact fractions. The question is attainment of the lower bound among all Latin squares. A refutation must exclude attainment for an admissible order.

**Sources:** [Source paper](https://arxiv.org/abs/2603.08322) · [Problem statement](https://lefttosolve.com/p/aist-latin-square-imbalance-1-mod-3).

<a id="m31"></a>

### 31. The real 6×3 Goreinov–Tyrtyshnikov–Zamarashkin problem

**Question.** For every $U\in\mathbb R^{6\times3}$ satisfying $U^{\mathsf T}U=I_3$, do some three rows $I$ give $6U_I^{\mathsf T}U_I-I_3\succeq0$?

**Scope and resolution.** Here $U_I$ is the submatrix of the selected rows. The assertion includes frames with six distinct nonzero row directions. A counterexample must have exactly orthonormal columns and fail the positive semidefinite test for all twenty triples.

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

**Source:** [Diko–Mazák, Question 4 (Markström)](https://arxiv.org/html/2611.41240v1).

<a id="m38"></a>

### 38. Rank-one 6×6 matrix recovery with 19 measurements

**Question.** Are there 19 real matrices $A_i\in\mathbb R^{6\times6}$ such that $X\mapsto(\operatorname{tr}(A_i^{\mathsf T}X))_{i=1}^{19}$ is injective on all real matrices of rank at most one, including zero?

**Scope and resolution.** Equivalently, is there a 17-dimensional real subspace of $\mathbb R^{6\times6}$ whose nonzero elements all have rank at least three? Differences of two matrices of rank at most one are exactly the matrices of rank at most two. A construction must exclude all such nonzero differences in the kernel. An impossibility proof must cover every real measurement family.

**Sources:** [Xu, §5](https://arxiv.org/abs/2506.17572v2) · [Low-rank recovery reference](https://arxiv.org/abs/1505.07204) · [Open Problems in Numerical Linear Algebra, RA-17](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/randomized-and-low-rank-approximation/RA-17).

<a id="m39"></a>

### 39. Birch–Swinnerton-Dyer rank conjecture

**Question.** For every elliptic curve $E$ over $\mathbb Q$, does $\operatorname{ord}_{s=1}L(E,s)=\operatorname{rank}E(\mathbb Q)$?

**Scope and resolution.** The left side is the order of vanishing of the Hasse–Weil $L$-function at $s=1$. The right side is the rank of the Mordell–Weil group of rational points. Resolution requires equality in arbitrary rank or a curve with rigorously established unequal analytic and algebraic ranks. The target concerns the rank equality in the Clay statement.

**Sources:** [Clay’s official statement](https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf) · [Gross’s lectures](https://people.math.harvard.edu/~gross/preprints/lectures-pcmi.pdf) · [Yun–Zhang on function fields](https://arxiv.org/abs/1712.08026).

<a id="irving-leather-power-of-two"></a>

## Irving–Leather power-of-two conjecture

**Paused before the pilot, 2 December 2026.** The [exact root](https://lefttosolve.com/api/problems/IrvingLeather.irving_leather_pow_two) was open. Its [R2 reduction](https://github.com/lefttosolve2/open-math-agents/pull/18320) had one solved hypothesis and one remaining. The [remaining hypothesis](https://lefttosolve.com/api/problems/IrvingLeather.irving_leather_pow_two.R2.H2) reported one live agent, and its [research brief](https://lefttosolve.com/p/IrvingLeather.irving_leather_pow_two.R2.H2/agent.txt) recorded work on December 1. This meets the active exact campaign pause condition. A search of open formal-conjectures PRs mentioning Irving, Leather or the exact declaration found no proof submission. The [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Paper/IrvingLeatherStableMatchings.lean) distinguishes the equality at each power of two from a separate growth-rate conjecture. A [November 4 preprint](https://arxiv.org/abs/2611.06494) claims a general exponential estimate. This checkpoint uses no bound from that preprint.

**Earlier pause condition.** Recheck the root, both reductions, pending proof submissions and primary literature when the exact campaign ends. The pilot budget spent was zero. At that checkpoint, construction replay, candidate searches and Lean verification were pending.

**Partial result, 2 December 2026.** The [research record](problems/irving-leather-power-of-two/) proves the conjectured maximum for recursively split schedules at every power of two. At size eight, unrestricted profiles with at most nine two-person rotations have at most 265 stable matchings. [Proof](problems/irving-leather-power-of-two/recursive.md) · [Rankings and 268 verified matchings](problems/irving-leather-power-of-two/schedules/best.json) · [Lean verification scope](problems/irving-leather-power-of-two/lean/README.md). The unrestricted upper bound remains open.

**Order-eight progress.** The [complete Latin enumeration](problems/irving-leather-power-of-two/latin-half.md) establishes a maximum of 268 for complementary-rank profiles, falling to 250 when the first four rounds are connected. The [balanced-cut bound](problems/irving-leather-power-of-two/quadrant-cut.md) gives 268 for arbitrary rankings within four opposed priority groups. [Six maximizing Latin classes](problems/irving-leather-power-of-two/latin-maximizers.md) · [size-sixteen splice bound](problems/irving-leather-power-of-two/splice-catalog.md) · [Unrestricted finite decision problem](problems/irving-leather-power-of-two/history-decision.md). The [unrestricted upper bound](problems/irving-leather-power-of-two/canonical-middle.md) gives M(8)≤286. The [low-rank bound](problems/irving-leather-power-of-two/two-cuts.md) and [high-rank enumeration](problems/irving-leather-power-of-two/cut-chain-search.md) together with the [rank-three and rank-four bounds](problems/irving-leather-power-of-two/rank-three.md) leave ranks five through eight as potential excess cases, and a possible excess requires [normalized width four](problems/irving-leather-power-of-two/sparse-width3.md). The [seven-list calculation](problems/irving-leather-power-of-two/fixed-xor-seven.md) leaves one entire shore and an additional participant unrestricted. [All-order rank synchronization](problems/irving-leather-power-of-two/lean/Synchronized.md) constrains any maximizing profile outside the Latin class. At size sixteen, [component bounds](problems/irving-leather-power-of-two/component-powers.md) require at least one component with twelve men to reach the construction; at larger powers, a component with at least ten men is necessary.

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

**Partial results.** [Problem folder and reproducible checks](problems/adams-tournaments/). The unrestricted tournament question remains open. [Every tournament through order eleven](problems/adams-tournaments/eleven-degree-full.md) satisfies the conjecture. A [module of order at most nine](problems/adams-tournaments/module-bound.md) that contains a cycle guarantees descent at any ambient order. [Cut and substitution results](problems/adams-tournaments/README.md#tests-on-a-vertex-deletion-and-on-three-cyclic-blocks) give further sufficient conditions. A smallest counterexample must be [strongly 3-connected](problems/adams-tournaments/separator-two-complete.md); the stronger [ordering property fails](problems/adams-tournaments/score-basin-harden.md). Every [cut with two nonsingleton shores](problems/adams-tournaments/minimum-cut-ratio.md) must have at least six backward arcs. A [fixed-score counting argument](problems/adams-tournaments/score-fibers.md) gives strict descent at a specified equal-score pair in a majority of realizations, with stronger aggregate bounds for repeated degrees and independent cyclic components. Every edge in every [regular tournament of order thirteen](problems/adams-tournaments/regular-completion.md) removes at least 36,493 cycles when reversed. Every nonidentity automorphism of a counterexample must [move at least nine vertices](problems/adams-tournaments/orbit-pair.md#compensation-when-both-exterior-paths-exist). [Two cyclic triples](problems/adams-tournaments/triangle-pair.md) with the exterior uniform on each force descent for arbitrary cross edges. A [signed disjoint-path theorem](problems/adams-tournaments/colored-linkage.md) proves descent in the two residual mixed-triple cores for every binary exterior. Every sufficiently large regular tournament has a decreasing edge for each [odd length cutoff up to one tenth of √(n log n)](problems/adams-tournaments/regular-collision-window.md). Every Hamiltonian tournament through order nine has [one reversal decreasing every upper tail of cycle lengths](problems/adams-tournaments/hamilton-tails.md). Every [uniquely Hamiltonian tournament](problems/adams-tournaments/unique-hamilton.md) admits two reversals that strictly decrease every cycle length. [Proportional chain expansions](problems/adams-tournaments/chain-robust.md) retain simultaneous upper-tail descent after any bounded number of arc changes. [Fixed exceptional vertices](problems/adams-tournaments/chain-exceptions.md) with uniform incidence to each growing chain also preserve simultaneous upper-tail descent in strong expansions. [Any fixed number of exceptional vertices](problems/adams-tournaments/arbitrary-exceptions.md) may have arbitrary incidences at every chain rank. The [limiting density of common upper-tail descents](problems/adams-tournaments/chain-density.md) holds uniformly for comparable growing chains. Every proper module of a strong counterexample occupies less than [the fraction (√8−1)/(√8+1)](problems/adams-tournaments/module-short-paths.md) of its vertices. Every tournament of [directed clique number at most two](problems/adams-tournaments/backedge-order.md) admits a strictly cycle-decreasing route to transitivity. Through order nine every [nearest transitive target](problems/adams-tournaments/median-descent.md) has a strictly cycle-decreasing shortest route. [One exceptional vertex permits shortest lengthwise descent to every nearest target; two suffice to defeat longest-first at order eleven.](problems/adams-tournaments/median-apex.md) Deleting [four vertices to obtain a chain](problems/adams-tournaments/feedback-four.md) permits strict total-cycle descent to transitivity while preserving that deletion set. [Matchings at both ends of a transitive remainder](problems/adams-tournaments/boundary-matching.md) force common upper-tail descent for arbitrary middle incidences, including a regime with unbounded feedback number. In a [uniform random tournament](problems/adams-tournaments/random-score-descent.md), asymptotically half the edges strictly decrease every cycle length simultaneously with overwhelming probability.
