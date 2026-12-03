# Balanced cuts with at most two occupied entries per row

Fix a common product basis. Suppose each four-coordinate outcome has at most two extensions in the support. The following reduction permits arbitrary complex coefficients. It gives an exact construction test for any proposed support in this family.

Scale the tensor by 36 so each balanced flattening must be unitary. In each cut its bipartite support graph must consist of isolated edges and complete two-by-two blocks. Indeed a singleton row forces its sole entry to have magnitude one and its column to be a singleton. All remaining row and column degrees are two. Two rows meeting in exactly one column cannot be orthogonal. Consequently each component closes after four edges. Every row and column index must occur.

Build another graph on the occupied **words**, joining the two words in every two-element four-coordinate fibre, over all cuts. A singleton in any cut is isolated in this graph because its magnitude one fills its fibre in every cut. Adjacent words have complementary squared magnitudes summing to one. Each nontrivial connected component contains complete two-by-two blocks in every flattening.

* A bipartite component can be replaced by entries of magnitude one on either color class and zeros on the other. Each block becomes a permutation matrix up to phases. This preserves all cut equations simultaneously.
* On a component with an odd cycle all squared magnitudes must equal one half. For each rectangle write its four phases in turns as x, y, z, w in row-major order. Orthogonality is exactly $x-y-z+w=1/2\pmod 1$. These equations suffice across all cuts. After choosing phases and dividing by 36, the tensor has norm one.

For an exact feasibility test let R be the integer matrix of these signed rectangle equations. A solution exists if and only if every integer vector a with $a^tR=0$ has even coordinate sum. To see this, reduce R to Smith normal form using unimodular row and column operations. Each nonzero diagonal entry gives a surjective multiplication map on the circle. The zero rows require precisely the stated integral relations. Nonzero diagonal equations with half-integral right sides also have solutions with power-of-two denominators, since odd multiplication is invertible on every cyclic group of order a power of two. Thus restricting the search to real signs alone could discard viable complex phases.

## Size and alphabet restrictions

In a nontrivial component every occupied four-coordinate fibre contains exactly two words. Every occupied k-coordinate fibre with k at most four contains at least $2^{5-k}$ words. For downward induction choose an unfixed site that varies within the fibre and split there. Such a site exists because a four-coordinate refinement through any given word already contains two words.

If four sites use at most two symbols each in this component, they bound its total size by 32. Every one-site fibre has size at least 16, so each of the remaining sites also uses at most two symbols. Equality with the size floor 32 forces every four-site projection to contain all 16 binary patterns twice. The 37 binary Walsh characters of degrees zero, one and two are then mutually orthogonal on just 32 rows, which is impossible. Therefore **at least five sites use three or more symbols** in each nontrivial component, and the component has **at least 48 words**. Its size is divisible by four because it partitions into rectangles in every cut.

Nor can a nontrivial component be a coset of a subgroup of the coordinatewise additive group of eight six-level symbols, even if each component chooses its own symbol relabelings. Each four-coordinate projection has kernel of order two. On the binary Sylow subgroup, of dimension k, every four-coordinate projection has rank k−1. The rank bound gives k at most five. If k is at most four, a four-set containing a basis of the generator columns has full rank, a contradiction. Thus k is five and every four columns are independent. The binary dual then has dimension three and minimum distance at least five. Its seven nonzero words would have total weight at least 35, whereas each of the eight coordinates contributes at most four.

A solution must have at least one odd-cycle component. Otherwise collapsing all components would yield a 1,296-word solution, excluded by the [support bound](support.md). These restrictions leave open the existence of nonlinear components meeting all 35 pairs of cut equations.

## Exact positive control

Run `python3 sparse_fibres.py` in this directory. The verifier reads the existing [four-party coefficient table](ring_search.cpp), checks each cut support and each rectangle phase parity, and returns 12 singleton words and one nonbipartite 48-word component with 36 distinct rectangles. This tests the support and phase reduction on a known four-party solution. The eight-party size argument above uses four-site fibres. [Pandya, Table 1](https://arxiv.org/html/2610.16673v1)
