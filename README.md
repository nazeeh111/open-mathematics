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

[14 · Binary pallet loading](problems/14-pallet-loading/) gives exact restricted algorithms and proves that some optimal layouts require exponentially many explicitly listed grid blocks while admitting short recursive certificates. A width-period theorem gives NP certificates for polynomial normalized short side. General NP membership remains open.

[16 · Hamiltonian tetrahedralizations](problems/16-hamiltonian-tetrahedralization/) proves finite bounds of 15 vertices in general and 26 for polytopes with at most one nontriangular facet. A 157-cell Hamiltonian cycle handles one 84-vertex type that defeats every pulling apex. The general question remains open.

[10 · Binary aperiodic Golay lengths](problems/10-golay-pairs/) excludes lengths 106, 116, 122, 130, 136, 146 and 148. The [paper](problems/10-golay-pairs/paper.pdf) and exact searches establish the length classification through 163. A [companion paper](problems/10-golay-pairs/filter-descent.pdf) proves that the reduced modular factors of a smallest counterexample have effective degree at least ten and at least five nonzero terms, rising to six away from the prime five and to seven outside the primes 5, 13 and 17. The all-length conjecture remains open. Products from [seven listed ternary seeds](problems/10-golay-pairs/weight13-product.md) descend by 26. Lean verifies the [field-thirteen ternary recurrence](problems/10-golay-pairs/ternary-trinomials.md). The [signed affine symmetry theorem](problems/10-golay-pairs/odd-affine-symmetry.md) applies at every odd half-length greater than one. At the first unsettled length, 164, neither agreement mask admits a [nonzero signed cyclic shift](problems/10-golay-pairs/length164/half_reflection.md).

[24 · P versus NP](problems/24-p-vs-np/) remains open. A parameter audit bounds the address width and database length needed by an auxiliary retrieval scheme used in subexponential SAT counting.

## Repository layout

- `proofs/` for written proofs.
- `lean/` for Lean formalizations.
- `papers/` for manuscripts and associated materials.
- `code/` for research scripts and supporting code.

Add directories as corresponding material becomes available. Use the research target ID to identify related files.
