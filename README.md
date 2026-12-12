# Open Mathematics

Public repository for open research in mathematics.

[Research plan and target index](RESEARCH_PLAN.md) · [Research engine · methods project](RESEARCH_PLAN.md#m20) · [Prior work](#prior-work)

## Research queue

- [18 · Qubit minimum-output-entropy additivity](RESEARCH_PLAN.md#m18)
- [21 · Hebbian learning stability](RESEARCH_PLAN.md#m21)
- [22 · Multi-unit prophet inequality](RESEARCH_PLAN.md#m22) · [Partial result in open PR #1](https://github.com/nazeeh111/open-mathematics/pull/1)
- [28 · Catch-Up optimal draw](RESEARCH_PLAN.md#m28)
- [29 · Minimum modulus for unique multiset sums](RESEARCH_PLAN.md#m29)
- [30 · Latin-square imbalance at orders 1 modulo 3](RESEARCH_PLAN.md#m30)
- [31 · The real 6×3 Goreinov–Tyrtyshnikov–Zamarashkin problem](RESEARCH_PLAN.md#m31)
- [32 · Morley tetrahedra with four equal cross edges](RESEARCH_PLAN.md#m32)
- [33 · Four-color bound for 2-homogeneous cubic graphs](RESEARCH_PLAN.md#m33)
- [34 · Vertex deletion and 1-isolation in triangle-free cubic graphs](RESEARCH_PLAN.md#m34)
- [35 · Broom maximizers in ornamentation lattices](RESEARCH_PLAN.md#m35)
- [36 · Nice gluing for four-generator numerical semigroups](RESEARCH_PLAN.md#m36)
- [37 · Even-cycle decompositions of triangle-free 4-regular graphs](RESEARCH_PLAN.md#m37)
- [39 · Birch–Swinnerton-Dyer rank conjecture](RESEARCH_PLAN.md#m39)
- [40 · Shannon capacity of the seven-cycle](RESEARCH_PLAN.md#m40)
- [41 · Length-333 Legendre pairs](RESEARCH_PLAN.md#m41)
- [42 · Ten Layers — optimal sorting depth on 18 inputs](RESEARCH_PLAN.md#m42)

## Results

[01 · A 21-point representation of relation algebra 61₆₅](problems/01-relation-algebra-61-65/) answers Atkins’s Question 7.2 negatively. The result includes the paper, reproducible construction and Lean proof.

[02 · Binary avoidability of ABCDADC.CDADCBA](problems/02-formula-avoidability/) establishes avoidability index 2. The [paper](problems/02-formula-avoidability/paper.pdf) constructs the word and proves avoidance by finite descent. Two implementations reproduce the result. Lean checks the supporting lemmas and a sharp local obstruction.

[03 · Five-cut tangram avoidance](problems/03-five-cut-tangrams/) establishes $t(5)=5$ by a sharp four-letter obstruction and an infinite five-letter encoding. [Paper](problems/03-five-cut-tangrams/paper.pdf) · [Certificate replay](problems/03-five-cut-tangrams/verify.sh) · [Kernel-checked theorem](problems/03-five-cut-tangrams/lean/ExactAudit.lean)

[05 · Superlinear state avoidance](problems/05-state-avoidance/) disproves the 2n−2 bound. A 20,481-state binary automaton requires at least 43,531 letters to avoid its target. Lean checks the exact disproof. [Paper](problems/05-state-avoidance/paper.pdf)

[06 · Extremal total first-homology persistence](problems/06-extremal-persistence/) disproves Beers–Botnan Conjecture 34 with two explicit filtrations on twelve vertices. The [paper](problems/06-extremal-persistence/paper.pdf) gives the field-independent comparison of 520 with 519.

[08 · The universal four-involution group](problems/08-universal-involution-group/) has order $2^{268}$. A parity argument proves ordinary finiteness, and a separate calculation checks all involution-pair families. [Preprint](problems/08-universal-involution-group/paper.pdf) · [Certificates](problems/08-universal-involution-group/verification.md)

[12 · Discriminating three maximally entangled ququart states](problems/12-locc-triples/) gives a universal one-copy protocol using at most three classical messages and no auxiliary shared entanglement. [Paper](problems/12-locc-triples/paper/main.pdf) · [Reproduction and Lean coverage](problems/12-locc-triples/verification.md)

[14 · Binary pallet loading](problems/14-pallet-loading/) gives exact restricted algorithms and proves that some optimal layouts require exponentially many explicitly listed grid blocks while admitting short recursive certificates. A width-period theorem gives NP certificates for polynomial normalized short side. General NP membership remains open.

[15 · Two generators preserving the exponent](problems/15-two-generator-exponent/) answers Kourovka 20.49 negatively. A finite group of exponent 240 has no two-generated subgroup of exponent 240. [Paper](problems/15-two-generator-exponent/paper.pdf) · [Exact certificate](problems/15-two-generator-exponent/local-test/nonsplit/scaling/fixed-parity/README.md)

[16 · Hamiltonian tetrahedralizations](problems/16-hamiltonian-tetrahedralization/) covers all simple and two-plane hulls, all triangle-free hulls of maximum degree four, and marked attachments along triangular and quadrilateral sections. Verified finite bounds are 16 vertices in general and 28 with at most one nontriangular facet. TOPP 29 remains open. [Preprint](problems/16-hamiltonian-tetrahedralization/marked-contacts.pdf)

[09 · Three-row map folding](problems/09-map-folding/) remains open in the [unrestricted model](RESEARCH_PLAN.md#m09). The [preprint](problems/09-map-folding/changing-page.pdf) counts folds with one implicit stack and proves an exponential lower bound for grammars of valid orders. [Source and checks](problems/09-map-folding/changing-page.md) The [crossing-moment extension](https://github.com/nazeeh111/open-mathematics/pull/11) is in an open pull request.

[10 · Binary aperiodic Golay lengths](problems/10-golay-pairs/) excludes lengths 106, 116, 122, 130, 136, 146 and 148. The [paper](problems/10-golay-pairs/paper.pdf) and exact searches establish the length classification through 163. A [companion paper](problems/10-golay-pairs/filter-descent.pdf) proves that the reduced modular factors of a smallest counterexample have effective degree at least ten and at least five nonzero terms, rising to six away from the prime five and to seven outside the primes 5, 13 and 17. The all-length conjecture remains open. Products from [seven listed ternary seeds](problems/10-golay-pairs/weight13-product.md) descend by 26. Lean verifies the [field-thirteen ternary recurrence](problems/10-golay-pairs/ternary-trinomials.md). The [signed affine symmetry theorem](problems/10-golay-pairs/odd-affine-symmetry.md) applies at every odd half-length greater than one. At the first unsettled length, 164, neither agreement mask admits a [nonzero signed cyclic shift](problems/10-golay-pairs/length164/half_reflection.md). The [length-164 preprint](problems/10-golay-pairs/length164/descent.pdf) proves half-length descent when both agreement masks repeat or complement their halves at length $4m$ with $m$ odd. At 164 the [exhaustive exclusion](problems/10-golay-pairs/length164/split.md) of multiplicities $(4,1)$ leaves two patterns up to interchange, $(4,0)$ against $(0,4)$ and $(3,1)$ against $(1,3)$.

[19 · Convex integer lattice tiles](problems/19-integer-lattice-tiles/) answers Novaga–Song Question 16 negatively. Every sequence has limiting inferior of the surface-area ratio at least $1.41912764\ldots>\sqrt2$. [Paper](problems/19-integer-lattice-tiles/paper.pdf) · [LaTeX](problems/19-integer-lattice-tiles/paper.tex)

[24 · P versus NP](problems/24-p-vs-np/) remains open. A parameter audit bounds the address width and database length needed by an auxiliary retrieval scheme used in subexponential SAT counting.

[Irving–Leather power-of-two conjecture](problems/irving-leather-power-of-two/) · **M(8) = 268** for arbitrary complete strict rankings by a [computer-assisted proof](problems/irving-leather-power-of-two/paper.pdf). The unrestricted equality for every power of two remains open. [Replay and scope](problems/irving-leather-power-of-two/marked-cut.md).

[APN family and CCZ-equivalence to permutations](problems/apn-ccz/) · Verified prior written resolution. Zz-Crypt’s Moore-determinant and Walsh-space argument, combined with the known cases, excludes every affine permutation certificate in positive even dimension.

[38 · Rank-one 6×6 matrix recovery](problems/38-rank-one-recovery/) · **Yes, 19 measurements suffice.** [Yang and Wang’s Theorem 5.1](https://hexagonmath.org/pdf/2612.01101v1#page=20) gives existence. The [verification note](problems/38-rank-one-recovery/verification.pdf) supplies [19 explicit matrices](problems/38-rank-one-recovery/measurements.json) with entries in $\{-1,0,1\}$ and proves that their common kernel contains no nonzero real matrix of rank at most two.

[23 · Proper learning of decision trees](problems/23-decision-tree-learning/) gives a [counterexample to greedy size bounds and a learner parameterized by excess depth over error](problems/23-decision-tree-learning/average-depth.pdf), the exact leaf-budget tradeoff for translation-equivariant parity extensions and an oracle algorithm for recovering a sparse character under approximate symmetry. The unrestricted learning question remains open. [Tolerant learner for hidden restrictions to bounded degree](problems/23-decision-tree-learning/degree-backdoors.pdf) · [Sharp pinning depth, three-query recovery and balanced-cut communication](problems/23-decision-tree-learning/coordinate-pinning.pdf) · [Parity extensions and Hitting Set extraction with one or several frequencies](problems/23-decision-tree-learning/paper.pdf) · [Influence-ranking lower bound](problems/23-decision-tree-learning/adaptive-greediness.pdf) · [Joint-query learner and its runtime limit](problems/23-decision-tree-learning/joint-queries.pdf) · [Low-overlap learner and exact-certificate query bound](problems/23-decision-tree-learning/support-overlap.md) · [Reduction for arbitrary targets](problems/23-decision-tree-learning/address-mask.pdf) · [Approximate certificates and path hints](problems/23-decision-tree-learning/path-advice.md) · [XOR padding and uniform-error cost](problems/23-decision-tree-learning/xor-transfer.md) · [Edge-encoding hardness check](problems/23-decision-tree-learning/uniform-edge.md) · [Proper linear-sketch learner](problems/23-decision-tree-learning/linear-sketch.md) · [Constant-size-gap testing reduction](problems/23-decision-tree-learning/tolerant-blocks.md) · [Hardness for overlapping witness search](problems/23-decision-tree-learning/overlapping-search.pdf) · [Nonlinear routing paths](problems/23-decision-tree-learning/spectral-paths.pdf) · [Tolerant Fourier estimates](problems/23-decision-tree-learning/tolerant-spectrum.pdf) The [deadline compiler and multiplexer reduction](problems/23-decision-tree-learning/xor-deadlines.pdf) learn targets near disjoint XORs and show that general learning reduces to targets far from such decompositions. The revised paper also bounds the approximate leaf count after adding independent address gadgets. The [local certificate paper](problems/23-decision-tree-learning/conflict-hints.pdf) bounds the cost of a certificate found by queries and shows where its coordinates can miss the paths of an accurate tree.

[Ádám’s conjecture for tournaments](problems/adams-tournaments/) remains open. Partial proofs cover two transitive parts and deletion of four vertices. Exact searches cover [all tournaments through order eleven](problems/adams-tournaments/eleven-degree-full.md) and cyclic Cayley tournaments through order 19. Every nontransitive module through order nine also supplies a decreasing edge in any surrounding tournament. [Module criterion](problems/adams-tournaments/universal-module.md) · [One-vertex extensions](problems/adams-tournaments/pivot-cut.md) · [Two-vertex separators](problems/adams-tournaments/separator-two-complete.md) · [Five-edge cuts](problems/adams-tournaments/minimum-cut-ratio.md) · [Ordering counterexamples](problems/adams-tournaments/score-basin-harden.md) Every edge in every [regular tournament of order thirteen](problems/adams-tournaments/regular-completion.md) removes at least 36,493 cycles when reversed. Every tournament of [directed clique number at most two](problems/adams-tournaments/backedge-order.md) admits a strictly cycle-decreasing route to transitivity. Deleting [four vertices to obtain a chain](problems/adams-tournaments/feedback-four.md) permits strict total-cycle descent to transitivity while preserving that deletion set. In a [uniform random tournament](problems/adams-tournaments/random-score-descent.md), asymptotically half the edges strictly decrease every cycle length simultaneously with overwhelming probability.

[27 · Alon–Jaeger–Tarsi](problems/27-alon-jaeger-tarsi/) remains open in general. [Nowhere-zero vectors in dimension fifteen](problems/27-alon-jaeger-tarsi/fifteen.pdf) proves existence through dimension fifteen for every eligible field. [LaTeX and certificates](problems/27-alon-jaeger-tarsi/fifteen-arxiv.zip)

## Prior work

These eight investigations are off the active queue. Their partial results, credits and supporting files remain in the original directories.

[04 · Character tables and derived length](problems/04-character-tables/) gives a lower bound of 65,536 on the common order of a witness with derived lengths two and four. [Statement](RESEARCH_PLAN.md#m04)

[07 · Golomb’s punctured de Bruijn conjecture](problems/07-punctured-de-bruijn/) records verification through order ten and excludes order-eleven counterexamples of linear complexity below 77. The unrestricted conjecture remains open in this investigation. The [structural results](problems/07-punctured-de-bruijn/#structural-results-from-the-resumed-investigation) exclude single cross-join counterexamples and settle the quadratic-filter case at power-of-two orders. The [final window-first experiment](problems/07-punctured-de-bruijn/final/) identifies exact failed lags at orders eleven and fifteen. [Statement](RESEARCH_PLAN.md#m07)

[11 · Möbius bands for 11n36](problems/11-knot-11n36/) verifies a locally flat Möbius band and a smooth punctured Klein bottle. The smooth nonorientable four-genus remains 1 or 2. [Statement](RESEARCH_PLAN.md#m11)

[13 · Exact counting of simple polygonalizations](problems/13-polygonalization-counting/) gives exact fixed-parameter algorithms in the number of interior points or the number of points off a most populated line. [Statement](RESEARCH_PLAN.md#m13)

[17 · Slope number at maximum degree four](problems/17-degree-four-slopes/) gives a twelve-vertex 4-regular graph with slope number exactly six. Existence of an absolute bound remains open. A [single rational palette suffices at bounded treewidth](problems/17-degree-four-slopes/tree-partitions.md), and [48 slopes suffice for two commuting generators](problems/17-degree-four-slopes/commuting-factors.md). [Polynomial growth and the remaining components](problems/17-degree-four-slopes/growth.md) [High-girth expanding covers with four prescribed directions](problems/17-degree-four-slopes/four-slope-covers.md). [Matching reduction and bounded-size case](problems/17-degree-four-slopes/matching-reduction.md). [Sharp six-incidence terminal bound](problems/17-degree-four-slopes/subcubic-terminals.md) and [14 directions for the permutation chains](problems/17-degree-four-slopes/permutation-redraw.md). [Connected rational five-palette pin](problems/17-degree-four-slopes/five-palette-pin.md). [Six-slope parameter criterion and degree bounds](problems/17-degree-four-slopes/palette-limits.md). [Bipartite quartic example requiring five](problems/17-degree-four-slopes/bipartite-palettes.md). [Twelve vertices are necessary and sufficient to force six slopes](problems/17-degree-four-slopes/eleven-vertices.md). [Fixed-palette path extensions](problems/17-degree-four-slopes/long-paths.md). [Both minimum-order obstructions](problems/17-degree-four-slopes/twelve-vertices.md). [Graphs without admissible quartic splits](problems/17-degree-four-slopes/splitting.md). [A common palette for iterated vertex truncations](problems/17-degree-four-slopes/iterated-truncations.md). [Reduction to K₄-free graphs](problems/17-degree-four-slopes/clique-free.md). [Quartic completion and sparse inputs](problems/17-degree-four-slopes/regular-completion.md). [Reduction to 4-edge-connected quartic components](problems/17-degree-four-slopes/four-edge-connected.md). [Simultaneous K₄-free and 4-edge-connected reduction](problems/17-degree-four-slopes/combined-reduction.md). [Fixed-position inverse splits](problems/17-degree-four-slopes/fixed-splits.md). [Linear vertex movement in general position](problems/17-degree-four-slopes/general-position-splits.md). [Terminal rigidity and its full range on 17 slopes](problems/17-degree-four-slopes/generic-terminals.md). [Sixteen slopes for terminal matchings of span at least four](problems/17-degree-four-slopes/permutation-redraw.md#sixteen-slopes-for-a-matching-with-consecutive-endpoints). [Product obstruction with a common 12-slope drawing](problems/17-degree-four-slopes/permutation-redraw.md#a-limit-on-the-cartesian-product-method). [Three- and four-port gluing](problems/17-degree-four-slopes/port-gluing.md). [Five slopes for all 31 triangle-free quartics of order thirteen](problems/17-degree-four-slopes/thirteen-triangle-free.md). [Crossing insertions and cutwidth](problems/17-degree-four-slopes/crossing-splits.md). [Statement](RESEARCH_PLAN.md#m17)

[25 · Eight six-level parties](problems/25-ame-8-6/) remains open. An explicit normalized tensor attains 28 of 35 perfect cut pairs. An [exact tensor with five binary symmetries](problems/25-ame-8-6/five_near.md) has purity below $1/832$ on every four-site subset. Every solution requires at least 1,656 nonzero amplitudes in every product basis and has [at most five independent commuting projective product involutions](problems/25-ame-8-6/binary-symmetries.md). A [separate tensor](problems/25-ame-8-6/trit-sphere.md) has four-party purities below $1/856$. [Statement](RESEARCH_PLAN.md#m25)

[26 · Rational 4×4 matrix multiplication in at most 47 products](problems/26-rational-matrix-multiplication/) rules out savings within ten summands of either 48-product scheme and within [twelve slots of the DPS core](problems/26-rational-matrix-multiplication/core-local.md). The unrestricted question remains open. [Statement](RESEARCH_PLAN.md#m26)

[Star chromatic index of subcubic multigraphs](problems/star-chromatic-index/) · Open. A bounded diagnostic tests the coloring constraints on known examples and small multigraphs. Later work gives [reductions and mixed forest repairs](problems/star-chromatic-index/mixed-forest-repair.md). [Statement](RESEARCH_PLAN.md#star-chromatic-index)

## Repository layout

Each investigation lives in its own directory under `problems/`, named for the question it addresses. A problem directory holds the manuscript, verification notes, certificates and any Lean or scripted checks for that result.

- `RESEARCH_PLAN.md` records the target index and the status of each investigation.
- `problems/<id>/` holds one investigation and its reproduction material.
