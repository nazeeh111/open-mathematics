# The all-edge mean under cyclic substitution

For a tournament T let D(T) be the sum over its arcs of the individual reversal changes in the total simple-cycle count. A strictly negative D gives a decreasing reversal. The following profile comparison controls D on cyclic substitutions and provides exact calculations for regular examples. The [large-order theorem](dense-cuts.md) now implies D(T) < 0 for every sufficiently large regular tournament. Extending the inequality to all orders remains open.

Let hₖ count ordered tuples of k nonempty, mutually vertex-disjoint directed paths in a block H. Singletons are paths and unused vertices are allowed. Put h₀ = 1, and let Mₖ be the sum, over the same tuples, of their numbers of occupied vertices. Both sequences are extended by zero beyond the block size. Define bₖ to be the sum of the individual reversal changes in hₖ over all edges of H. Then

$$b_k=k h_{k+1}-2(M_k-kh_k).$$

Indeed, deleting a distinguished arc of a k-tuple splits one path into two consecutive paths in a (k+1)-tuple. There are Mₖ−khₖ deletions. Conversely, choose any of the k gaps of a (k+1)-tuple. The edge between the previous path's end and the next path's start either joins the paths immediately or permits the join after it is reversed. Thus the k hₖ₊₁ choices count the lost and gained tuples together. Subtracting twice the losses gives the formula.

## A sufficient condition for strict descent of the mean

**Theorem.** Suppose bₖ ≤ 0 for every k ≥ 1 in H. Then D(T) < 0 for the tournament T obtained by arranging three copies of H cyclically, with all edges from each block to the next. The condition can be tested on H alone, without checking its original cycle drift.

Write m for the order of H. The [cross-edge formula](apex_cayley.md) gives

$$D_{\rm cross}=3\sum_{k\ge0}h_{k+1}^2(h_k-h_{k+1})-3m^2.$$

A mixed cycle with k runs in each block contributes to a total of hₖ³/k mixed cycles: choosing the first run in the first block gives k representations. Changing one block by an internal reversal changes exactly one of the three factors. Thus the all-edge sum is

$$D(T)=D_{\rm cross}+3D(H)+3\sum_{k\ge1}b_k h_k^2/k.$$

For k ≥ 1, the arithmetic-geometric mean inequality gives 3hₖ₊₁²hₖ ≤ 2hₖ₊₁³+hₖ³. Sum after splitting off k = 0. This yields

$$D_{\rm cross}\le 3h_1^2-2h_1^3-3m^2.$$

If R(H) denotes the number of directed cycles with a distinguished starting vertex, then D(H) = h₁−m(m+1)/2−2R(H). To see this, exclude singletons and direct arcs from h₁. Every remaining path whose start beats its end is a gain at that edge. Every other path closes to a rooted cycle and is a loss. Therefore

$$D(T)\le 3h_1+3h_1^2-2h_1^3-3m(3m+1)/2.$$

For m ≥ 2 we have h₁ ≥ 3 and the right side is negative. For m = 1 the triangle has D = −3. This proves the theorem.

## Propagating the path-profile comparison

Suppose the nonzero sequence (h₀,…,hₘ) is log-concave. In a cyclic substitution of three identical copies of H, the sum of changes in *each* ordered path-tuple count over **cross-edges** is nonpositive.

To verify this, fix the numbers of block runs in each of the k ordered paths. A tuple determines k walks of block labels with these lengths, together with disjoint realizations of their runs. If the three blocks occur a total of c₀,c₁,c₂ times, the number of realizations of these words is Φ(c) = h(c₀)h(c₁)h(c₂), where h(j) = hⱼ. A path with at least two runs has possible cross-edge changes at its transitions. Fix one such transition in one distinguished path. All other traversals in all the words move clockwise. The losses use a clockwise transition at the distinguished position, the gains a counterclockwise transition there. A realized tuple has pairwise distinct vertices, so a gained tuple uses the newly reversed concrete edge exactly once. This pairing of signed terms counts the cross-edge sum at the specified path and position.

A symmetric function on triples of nonnegative counts is raised by balancing if transferring one unit from a coordinate at least two larger than another to the smaller one never decreases the function. The initial Φ has this property by log-concavity, including the zero extension beyond m. The block counts in a clockwise walk differ by at most one. Its three possible starting blocks give a permutation-invariant multiset of such count vectors w. Replacing any symmetric function F raised by balancing by the sum of F(c+w) over these starts preserves both properties. Indeed if two coordinates of c differ by at least two, the same two coordinates after adding w differ by at least one. For difference one the transfer exchanges them and F is unchanged. For larger difference apply the balancing assumption.

Successively sum over the unmodified paths in this way. The resulting symmetric function is maximized, at each fixed total count, by any triple with discrepancy at most one. For each start of the distinguished path its clockwise word achieves exactly such a triple. The word with its one counterclockwise transition has the same total count. Thus gains are bounded by losses. Sum over all run counts, distinguished paths and transition positions to obtain the assertion.

In particular, if the base has both log-concave h and bₖ ≤ 0 for all k, the expanded tournament also has bₖ ≤ 0 for every k. Indeed, each internal reversal affects just one factor in the nonnegative block-word expansion, so its sum over all edges within that copy has the sign of the corresponding base b entry (summing over words when necessary). This propagation step does not itself establish log-concavity of the expanded sequence.

## Exact evaluation on regular towers

For three possibly different blocks define h and M separately in each. A single block word of cyclic labels has some nonempty number of runs. If the length is 3k, it visits each block k times and has three possible starts. If the length is 3k+1 or 3k+2, respectively the first or first two blocks have one additional run. Multiplying the indicated h entries and summing gives the total number of paths, including singletons. The total rooted-cycle count is the sum of the three internal rooted counts plus

$$\sum_{k\ge1}\frac{M^{(0)}_k h^{(1)}_k h^{(2)}_k+h^{(0)}_k M^{(1)}_k h^{(2)}_k+h^{(0)}_k h^{(1)}_k M^{(2)}_k}{k}.$$

The numerator weights every mixed cycle by its occupied vertex count over its k run-rootings. The path-minus-twice-rooted-cycle identity above now gives the all-edge sum.

For another level of substitution, evaluate the entire h and M sequences of this new tournament. A single clockwise word has generating series

$$G(x,y,z)=\frac{x+y+z+xy+yz+zx+3xyz}{1-xyz}.$$

Thus the number of ordered k-word lists of occupancy (i,j,l) is the corresponding coefficient of Gᵏ. Multiplying by the three block profile entries counts realizations; replacing each h-factor by M in turn and summing weights the realizations by their total occupancy. The implementation obtains successive coefficient arrays by multiplying by the numerator and dividing by 1−xyz, with exponents bounded by the actual block sizes.

The [checker](regular-mean.py) starts from regular clockwise tournaments of orders 3, 5, 7, 9, 11 and samples additional regular blocks by seeded directed-triangle reversals. It considers all ordered triples from the distinct profiles in each sample. All 1,101 profile triples give a strictly negative total. Further repeated substitutions of identical blocks yield exact negative totals through order 243, including a nontrivial threefold composition at order 189. Every evaluated inner profile passed the log-concavity and b tests. Regularity holds throughout because the three constituents have equal size and are internally regular. A direct full-tournament evaluation at order nine checks all h and M entries, and direct cycle recounts after all 36 individual arc reversals independently check D there.

Run `python3 regular-mean.py` in the problem directory and compare its output with the [transcript](regular-mean.txt).
