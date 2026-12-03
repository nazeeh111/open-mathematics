# Open Mathematics

Public repository for open research in mathematics.

[Research plan and target index](RESEARCH_PLAN.md)

## Results

[01 · A 21-point representation of relation algebra 61₆₅](problems/01-relation-algebra-61-65/) answers Atkins’s Question 7.2 negatively. The result includes the paper, reproducible construction and Lean proof.

[02 · Binary avoidability of ABCDADC.CDADCBA](problems/02-formula-avoidability/) establishes avoidability index 2. The [paper](problems/02-formula-avoidability/paper.pdf) constructs the word and proves avoidance by finite descent. Two implementations reproduce the result. Lean checks the supporting lemmas and a sharp local obstruction.

[03 · Five-cut tangram avoidance](problems/03-five-cut-tangrams/) establishes $t(5)=5$ by a sharp four-letter obstruction and an infinite five-letter encoding. [Paper](problems/03-five-cut-tangrams/paper.pdf) · [Certificate replay](problems/03-five-cut-tangrams/verify.sh) · [Kernel-checked theorem](problems/03-five-cut-tangrams/lean/ExactAudit.lean)

[05 · Superlinear state avoidance](problems/05-state-avoidance/) disproves the 2n−2 bound. A 20,481-state binary automaton requires at least 43,531 letters to avoid its target. Lean checks the exact disproof. [Paper](problems/05-state-avoidance/paper.pdf)

[06 · Extremal total first-homology persistence](problems/06-extremal-persistence/) disproves Beers–Botnan Conjecture 34 with two explicit filtrations on twelve vertices. The [paper](problems/06-extremal-persistence/paper.pdf) gives the field-independent comparison of 520 with 519.

[07 · Golomb’s punctured de Bruijn conjecture](problems/07-punctured-de-bruijn/) records verification through order ten and excludes order-eleven counterexamples of linear complexity below 77. The unrestricted conjecture remains open in this investigation. The [structural results](problems/07-punctured-de-bruijn/#structural-results-from-the-resumed-investigation) exclude single cross-join counterexamples and settle the quadratic-filter case at power-of-two orders. The [final window-first experiment](problems/07-punctured-de-bruijn/final/) identifies exact failed lags at orders eleven and fifteen.

[11 · Möbius bands for 11n36](problems/11-knot-11n36/) verifies a locally flat Möbius band and a smooth punctured Klein bottle. The smooth nonorientable four-genus remains 1 or 2.

[12 · Discriminating three maximally entangled ququart states](problems/12-locc-triples/) gives a universal one-copy protocol using at most three classical messages and no auxiliary shared entanglement. [Paper](problems/12-locc-triples/paper/main.pdf) · [Reproduction and Lean coverage](problems/12-locc-triples/verification.md)

[14 · Binary pallet loading](problems/14-pallet-loading/) gives exact restricted algorithms and proves that some optimal layouts require exponentially many explicitly listed grid blocks while admitting short recursive certificates. A width-period theorem gives NP certificates for polynomial normalized short side. General NP membership remains open.

[15 · Two generators preserving the exponent](problems/15-two-generator-exponent/) answers Kourovka 20.49 negatively. A finite group of exponent 240 has no two-generated subgroup of exponent 240. [Paper](problems/15-two-generator-exponent/paper.pdf) · [Exact certificate](problems/15-two-generator-exponent/local-test/nonsplit/scaling/fixed-parity/README.md)

[16 · Hamiltonian tetrahedralizations](problems/16-hamiltonian-tetrahedralization/) proves finite bounds of 15 vertices in general and 26 for polytopes with at most one nontriangular facet. A 157-cell Hamiltonian cycle handles one 84-vertex type that defeats every pulling apex. The general question remains open.

[10 · Binary aperiodic Golay lengths](problems/10-golay-pairs/) excludes lengths 106, 116, 122, 130, 136, 146 and 148. The [paper](problems/10-golay-pairs/paper.pdf) and exact searches establish the length classification through 163. A [companion paper](problems/10-golay-pairs/filter-descent.pdf) proves that the reduced modular factors of a smallest counterexample have effective degree at least ten and at least five nonzero terms, rising to six away from the prime five and to seven outside the primes 5, 13 and 17. The all-length conjecture remains open. Products from [seven listed ternary seeds](problems/10-golay-pairs/weight13-product.md) descend by 26. Lean verifies the [field-thirteen ternary recurrence](problems/10-golay-pairs/ternary-trinomials.md). The [signed affine symmetry theorem](problems/10-golay-pairs/odd-affine-symmetry.md) applies at every odd half-length greater than one.

[19 · Convex integer lattice tiles](problems/19-integer-lattice-tiles/) answers Novaga–Song Question 16 negatively. Every sequence has limiting inferior of the surface-area ratio at least $1.41912764\ldots>\sqrt2$. [Paper](problems/19-integer-lattice-tiles/paper.pdf) · [LaTeX](problems/19-integer-lattice-tiles/paper.tex)

[24 · P versus NP](problems/24-p-vs-np/) remains open. A parameter audit bounds the address width and database length needed by an auxiliary retrieval scheme used in subexponential SAT counting.

[Irving–Leather power-of-two conjecture](problems/irving-leather-power-of-two/) · Open. The conjectured maximum holds for recursively split schedules at all powers of two. At order eight a complete enumeration establishes 268 for complementary-rank Latin profiles, and the unrestricted maximum lies between 268 and 311.

[APN family and CCZ-equivalence to permutations](problems/apn-ccz/) · Verified prior written resolution. Zz-Crypt’s Moore-determinant and Walsh-space argument, combined with the known cases, excludes every affine permutation certificate in positive even dimension.

[Star chromatic index of subcubic multigraphs](problems/star-chromatic-index/) · Open. A bounded diagnostic tests the coloring constraints on known examples and small multigraphs.

[17 · Slope number at maximum degree four](problems/17-degree-four-slopes/) gives a twelve-vertex 4-regular graph with slope number exactly six. Existence of an absolute bound remains open. A [single rational palette suffices at bounded treewidth](problems/17-degree-four-slopes/tree-partitions.md), and [48 slopes suffice for two commuting generators](problems/17-degree-four-slopes/commuting-factors.md). [Polynomial growth and the remaining components](problems/17-degree-four-slopes/growth.md) [High-girth expanding covers with four prescribed directions](problems/17-degree-four-slopes/four-slope-covers.md). [Matching reduction and bounded-size case](problems/17-degree-four-slopes/matching-reduction.md). [Sharp six-incidence terminal bound](problems/17-degree-four-slopes/subcubic-terminals.md) and [14 directions for the permutation chains](problems/17-degree-four-slopes/permutation-redraw.md). [Connected rational five-palette pin](problems/17-degree-four-slopes/five-palette-pin.md). [Six-slope parameter criterion and degree bounds](problems/17-degree-four-slopes/palette-limits.md). [Bipartite quartic example requiring five](problems/17-degree-four-slopes/bipartite-palettes.md). [Twelve vertices are necessary and sufficient to force six slopes](problems/17-degree-four-slopes/eleven-vertices.md). [Fixed-palette path extensions](problems/17-degree-four-slopes/long-paths.md). [Both minimum-order obstructions](problems/17-degree-four-slopes/twelve-vertices.md). [Graphs without admissible quartic splits](problems/17-degree-four-slopes/splitting.md). [A common palette for iterated vertex truncations](problems/17-degree-four-slopes/iterated-truncations.md). [Reduction to K₄-free graphs](problems/17-degree-four-slopes/clique-free.md). [Quartic completion and sparse inputs](problems/17-degree-four-slopes/regular-completion.md). [Reduction to 4-edge-connected quartic components](problems/17-degree-four-slopes/four-edge-connected.md). [Simultaneous K₄-free and 4-edge-connected reduction](problems/17-degree-four-slopes/combined-reduction.md).

[22 · Multi-unit prophet inequality](problems/22-multi-unit-prophet-inequality/) proves strict decrease for one choice at every horizon and for every capacity from $k$ through $k+3$ draws. Exact certificates also cover every capacity through shorter horizon 16. The general adjacent-horizon question remains open.

[23 · Proper learning of decision trees](problems/23-decision-tree-learning/) gives a [counterexample to greedy size bounds and a learner parameterized by excess depth over error](problems/23-decision-tree-learning/average-depth.pdf), the exact leaf-budget tradeoff for translation-equivariant parity extensions and an oracle algorithm for recovering a sparse character under approximate symmetry. The unrestricted learning question remains open. [Sharp pinning depth, three-query recovery and balanced-cut communication](problems/23-decision-tree-learning/coordinate-pinning.pdf) · [Parity extensions](problems/23-decision-tree-learning/paper.pdf) · [Influence-ranking lower bound](problems/23-decision-tree-learning/adaptive-greediness.pdf) · [Joint-query learner and its runtime limit](problems/23-decision-tree-learning/joint-queries.pdf) · [Low-overlap learner and exact-certificate query bound](problems/23-decision-tree-learning/support-overlap.md) · [Reduction for arbitrary targets](problems/23-decision-tree-learning/address-mask.pdf) · [Approximate certificates and path hints](problems/23-decision-tree-learning/path-advice.md) · [XOR padding and uniform-error cost](problems/23-decision-tree-learning/xor-transfer.md) · [Edge-encoding hardness check](problems/23-decision-tree-learning/uniform-edge.md) · [Proper linear-sketch learner](problems/23-decision-tree-learning/linear-sketch.md) · [Constant-size-gap testing reduction](problems/23-decision-tree-learning/tolerant-blocks.md) · [Hardness for overlapping witness search](problems/23-decision-tree-learning/overlapping-search.pdf) · [Nonlinear routing paths](problems/23-decision-tree-learning/spectral-paths.pdf) · [Tolerant Fourier estimates](problems/23-decision-tree-learning/tolerant-spectrum.pdf)

[Ádám’s conjecture for tournaments](problems/adams-tournaments/) remains open. Partial proofs cover two transitive parts and deletion of three vertices. Exact searches cover [all tournaments through order eleven](problems/adams-tournaments/eleven-degree-full.md) and cyclic Cayley tournaments through order 19. Every nontransitive module through order nine also supplies a decreasing edge in any surrounding tournament. [Module criterion](problems/adams-tournaments/universal-module.md) · [One-vertex extensions](problems/adams-tournaments/pivot-cut.md) · [Two-vertex separators](problems/adams-tournaments/separator-two-complete.md) · [Five-edge cuts](problems/adams-tournaments/minimum-cut-ratio.md) · [Ordering counterexamples](problems/adams-tournaments/score-basin-harden.md) Every edge in every [regular tournament of order thirteen](problems/adams-tournaments/regular-completion.md) removes at least 36,493 cycles when reversed. Every tournament of [directed clique number at most two](problems/adams-tournaments/backedge-order.md) admits a strictly cycle-decreasing route to transitivity.

[25 · Eight six-level parties](problems/25-ame-8-6/) remains open. An explicit normalized tensor attains 28 of 35 perfect cut pairs. An [exact tensor with five binary symmetries](problems/25-ame-8-6/five_near.md) has purity below $1/832$ on every four-site subset. Every solution requires at least 1,656 nonzero amplitudes in every product basis and has [at most five independent commuting projective product involutions](problems/25-ame-8-6/binary-symmetries.md).

[27 · Alon–Jaeger–Tarsi](problems/27-alon-jaeger-tarsi/) remains open in general. [Basis exchanges and exact weight-enumerator certificates](problems/27-alon-jaeger-tarsi/dimension13/README.md) prove existence through dimension thirteen over the five-element field.

## Repository layout

- `proofs/` for written proofs.
- `lean/` for Lean formalizations.
- `papers/` for manuscripts and associated materials.
- `code/` for research scripts and supporting code.

Add directories as corresponding material becomes available. Use the research target ID to identify related files.
