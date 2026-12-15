# Substitution at many scales

Use [the antichain bound](weighted-proof.md) as an input. The [replay](boundary-polynomial.py) uses integer polynomial arithmetic. Its [output](boundary-polynomial.txt) includes the 19 local envelopes.

## Statement

Write A(P,x) for the antichain polynomial of a no-return history, ordered by shared men. Put b₀=1, b₁=1+x, bᵢ₊₂=3bᵢ₊₁²−2bᵢ⁴. On 1 ≤ x ≤ 2 set xᵢ=bᵢ₊₁/bᵢ²−1. Then x₀=x and xᵢ₊₁=2−2/(1+xᵢ)² belongs to [1,2]. Starting the same sequence at xᵢ gives bᵣ(xᵢ)=bᵢ₊ᵣ(x)/bᵢ(x)^(2ʳ).

Fix a list of positive integers r₁,…,rₜ from {1,2,3}, read from the inside out. At a level r use a template history of order m=2ʳ. Replace each participant by a group of s copies, where s is the product of the earlier template sizes. In every slot (a visited template partnership, counted once through its entire duration), perform an independently chosen history on the two groups using the preceding list. Use the trivial history on one pair at the bottom. On leaving a slot, lift the template cycle by moving the current women of each group to the prescribed next group by any bijection. Decompose this permutation of positions into its cycles. Each lifted cycle covers the directed template cycle a positive integral number of times. Copies in different groups may have different labels at every step. Starting pairings and all later initial pairings must agree with the intervening exchanges. No partnership repeats, since in each slot a man meets only copies of its particular woman. Slots can be processed just before their exit, terminal slots last.

Only the outermost template is unrestricted. Every template strictly inside must satisfy the following conditions.

* The minimal and maximal events are full cuts of swaps, possibly the same cut.
* The past of the last event on each man's line involves every man. The analogous condition holds in reverse. This follows from saturation, since every visited woman can be traced back to her original owner.

The second condition propagates to substituted histories. Trace a final position in its terminal slot. Its past includes all men in the slot, hence every incoming lifted cycle. Continue through preceding slots. This traces the full template past and all copies of each man reached. The same applies in reverse.

**Theorem.** With k=∑rᵢ, every such history satisfies A(P,x) ≤ bₖ(x) for 1 ≤ x ≤ 2. The XOR construction attains equality for every list. In particular the maximum ordinary count in this class is aₖ. The template at each occurrence, including the initial and final pairings, can be chosen independently subject to the stated hypotheses. The proof does not show that unrestricted extremizers have a substitution structure.

## Three states

An ideal I with a subset of its minimal excluded events distinguished assigns values 1, star, 0 to events (included, distinguished, all others). Every positive event, including a star, requires all predecessors to be 1. Weight each star by x−1. The sum equals A(P,x). Interchanging 0 and 1 and reversing the history preserves these weights. Write P[S] for the order ideal of events whose entire past, including the event, uses only men in S. The sum restricted to positive events on S is A(P[S],x). This boundary polynomial has a nonnegative expansion in indicators of required subsets of S.

Define a majorant f on sets of men recursively. At a singleton f is identically 1. Suppose that the inner groups have size 2ⁱ. For T split into Tⱼ on the m groups, let W be the set of groups entirely contained in T. With Q the template and fⱼ from the initial slots, put

    f(T) = A(Q[W],xᵢ) ∏ⱼ fⱼ(Tⱼ).

Replace A(Q,xᵢ) at W full by bᵣ(xᵢ). This is an increase by the order-eight result, its order-four analogue and the trivial order-two bound. On four men width is at most two, there are at most six events and at most three full cuts (rank at most two and width of the join-irreducibles at most one). Thus the coefficientwise bound is 1+6x+3x². All factors still expand with nonnegative coefficients in demands for whole subsets. In particular f(empty)=1 and f(full)=bₖ. For the reversed history the same definition uses reversed final slots.

Here is the boundary estimate for histories using **only interior templates**. Take f and g built on the same list of levels, with independent templates at every occurrence, and identify their men by an arbitrary bijection. Sum over colorings where each man is red, blue or neutral, with sets R,B,N respectively. Then

    ∑ (x−1)^|N| f(R)² g(B)² ≤ bₖ₊₁.                                    (1)

An empty power, including 0^0, is one. Removing all-red and all-blue gives an upper bound of bₖ₊₁−2bₖ². The proof of (1) is below.

## Passing through a slot

Assume the actual inner boundaries are bounded by f, in both directions. For the full set of groups consider a three-state assignment to the substituted history. Mark a template event complete when every cycle over it has status 1. The completed events form an ideal I. A positive lifted cycle requires the terminal past of a man in each incoming slot, hence every actor of each such slot and all preceding lifted cycles on those groups. Thus positive activity on a noncomplete template event is possible only on the minimal complement of I. Its members use disjoint groups.

Without such activity, the current slots of I are free, contributing at most bᵢ per group. All earlier slots are forced to 1 and later ones to 0. Fix a minimal excluded cycle of length l. Index copies by their positions in one group and follow the lifted cycle around once to identify positions in all the other groups. The statuses on these s positions determine all lifted statuses over this event. An incoming slot, reversed with 0 and 1 exchanged, has positive events only on positions whose lifted status is 0. An outgoing slot has positive events only on positions of status 1. Stars contribute one factor x−1 per starred **cycle**. For a lifted cycle meeting the indexing group more than once, retain only its first star on that group and replace its other stars by zeros throughout this indexing. This weakens restrictions on incoming slots. The encoding remains injective, since the cycles are fixed and each retains its representative. The permutation of positions around the last step preserves the original constant statuses on each cycle. These conditions are necessary for all contributing assignments.

Exclude the constant zero and constant one cases. The former was included in the free baseline and the latter would be complete. For each group j the product hⱼ of its incoming and outgoing boundary majorants at the resulting color sets has weighted square sum at most bᵢ₊₁−2bᵢ² by (1). **A pointwise bound is also needed for l>2.** Each product hⱼ is at most bᵢ. To see this for a coloring with stars, turn every star into a red or blue position, increasing the product. If both colors occur, the resulting term of weight one is bounded by the proper square sum, which is at most bᵢ². With just one color the product is exactly bᵢ. This argument includes the all-neutral case and x=1. Cauchy–Schwarz on two groups, then the pointwise bound on the rest, bounds the total extra contribution by bᵢ^(l−2)(bᵢ₊₁−2bᵢ²). Together with the baseline this gives at most xᵢ bᵢˡ. Summing over I gives bᵢᵐ A(Q,xᵢ).

For a boundary T a positive lifted cycle needs every actor in each incoming group, so it projects into Q[W]. The same counting on W, with the other groups confined to their initial slots, gives A(Q[W],xᵢ) ∏ⱼ fⱼ(Tⱼ). This proves the boundary induction and the theorem once (1) is established. The case i=0 uses one copy per group. A lift of a swap with aligned, identical XOR slots attains every bound in the two-group calculation, by the aligned boundary recursion below. Equivalently, iterating the doubling identity gives A(XORₖ,x)=bₖ(x) and XOR respects every grouping in the list.

## Proof of (1)

Work up both trees simultaneously. After i binary levels have been processed, each current wire carries weights bᵢ² for each pure color and bᵢ₊₁−2bᵢ² for neutral. Divide all three by bᵢ², obtaining 1,1,y−1 with y=xᵢ. One level of size two is a whole-pair demand with value 1+y on a full pair, 1 otherwise, before squaring. For size four the initial paired assumption implies that on every proper set the surviving choices are just its whole pairs. At the full set the prescribed value is b₂(y). Thus a size-four level can be represented by two binary levels. For a size-eight level work directly with the four initial pairs. Every demand for whole groups is a union of pairs, since every event on a man requires his initial swap. This is true also for the demands from higher levels.

Expand all demands, on both sides, except the constant factors. A term is zero if some wire is required to be red and blue. Otherwise its weight, independent of the wiring, depends on the demands and the numbers of required red and blue wires. The bipartite graph on the pairs with an edge per wire is 2-regular, so choose a perfect matching. Replacing its edges by doubled edges and deleting the rest preserves all previously feasible terms. This aligns the pairs. The same argument will work for any arity when needed.

At a binary level now collapse the pairs. Each new wire has normalized pure weights (1+y)² and neutral weight (1+y)²−2. Restoring the divided factors gives the claimed weights at i+1.

For a size-eight level the four paired ports at each vertex give a 4-regular bipartite multigraph with n vertices per shore. After pairing, every edge has pure weights one and neutral weight q=(1+y)²−2. The vertex function before squaring is H(U)=A(Q[U],y) on the fully active ports U (identified with the corresponding men), with its full value replaced by b=b₃(y). Set c=b₄(y). Choose a perfect matching of the multigraph once. Expand just the higher demands. A feasible term forces p of the 2n vertices wholly active, where no two adjacent vertices may be forced. Their value is b^(2p). Remove them and their incident edges. The ports formerly adjacent to them are now unavailable. There are e=4(n−p) free edges.

**Network bound.** On this residual graph the sum is at most c^(e/4). Hence every feasible higher term is bounded by the contribution obtained from identifying whole eight-blocks along the fixed matching and giving each new wire pure weights b² and neutral weight c−2b². Newly feasible terms can only help. Restoring bᵢ² per original wire gives exactly the claimed weights at i+3. Repeating until just one wire remains proves (1), including the initial singleton case.

## Network bound

Put K=c/b²≥68/25. On each free edge, split the neutral contribution q equally between its ends. Assign each edge to one endpoint. If T is the set assigned to a vertex, its summed weight is

    G(T) = ∑_{U ⊆ T} (q/2)^(|T|−|U|) H(U)².

Use the tensor with entries W(T)=G(T) b^(−|T|/2), putting back b^(e/2) at the end. An edge connects opposite bits. For j available ports let Nⱼ denote the sum of squares of entries on those ports. For a nonempty proper split of the four ports, arrange the entries as a matrix M indexed by the two sides of the split. The local certificate gives

    N₀=1, N₁≤1.11, N₂≤1.38, N₃≤1.90, N₄≤2.94,
    ‖M Mᵀ‖_F ≤ 2.70.

For four parallel edges the exact two-vertex scalar in the original weights is at most c. In the W normalization it is at most K.

Use the fixed perfect matching in the original graph. A residual vertex of degree four has its mate still present with degree at least one. For two matched vertices of degree four contract all their common edges first. With one to three common edges the squared Frobenius norm of the result is a scalar product of the two Gram matrices, up to permutation and complementation of indices. It is at most 2.70². Four common edges are covered by the scalar estimate. Otherwise leave individual tensors uncontracted for now. For j from one to three the displayed constants imply Nⱼ ≤ K^(j/4) and N₄ Nⱼ ≤ K^((4+j)/4). Thus the product of all remaining Frobenius norms, including those of the joined pairs, is at most K^(e/4). Contracting along all edges between any two tensors never increases this product, by ordinary Cauchy–Schwarz. No self-edges arise because all parallel edges are taken together. This proves the claim after restoring b^(e/2).

## Local certificate

The six numbers H(D,1) on pairs D of ports equal 4+v_D, where v_D is the number of nonempty ideals in the corresponding two-unit prefix after the marks. The four triple numbers are bounded by the calculation in [the sparse proof](sparse-upper.md) with no cost restriction. Specifically, enumerate the two-unit prefixes up to relabeling with the same live masks and supports, then assign disjoint active sets to the four triple classes. For triple T, the ideals not using every mark in T contribute exactly 7+∑_{D⊂T} v_D. After all three marks, each allowed prefix ideal extends at most by the small-order maximum on its live members in the active set, including the empty continuation. Also cap this second contribution by the [six-person frontier](six-exact.txt), with the three two-unit entries required to be at least 1+v_D. The four-dimensional disjointness test and the ten coordinates use the same prefix. After domination and permutation there are 19 envelopes.

For a pair with upper value 4+v, use H(D,y) ≤ (1+y)² + (v−⌊v/3⌋)y + ⌊v/3⌋y². Indeed, beginning with two swaps, each further full cut introduces two new swaps and another incomparable pair. For a triple of upper value V use

    H(T,y) ≤ (1+y)³ + (V−8)y².

For the six men the c' full cuts are a chain and there are at least 3+2(c'−1) singletons. The extra cubic terms over the three marks are paid for by the extra singletons since y≤2. In the envelope with two pair values ten the four triple bounds are 20. For any dominated row use the sharper bound H(T,y) ≤ (1+y)b₂(y) there. With 20 ideals, the six-man link inequality gives at least nine singletons and triples together. If c'≤2 this gives at least seven singletons, and if c'≥3 the chain estimate suffices. With at most 19 ideals the coarser bound already suffices, since y²≥2y(y−1)(2−y).

The four-edge scalar sums over disjoint sets U,V of ports with weight q^(4−|U|−|V|)H(U)²H'(V)². Bound each term for |U|=|V|=2 by half the sum of the two fourth powers. All other terms separate because empty and singleton values are constant. The replay compares the resulting average of the two single-vertex expressions with c. For the tensor comparisons clear the factors (2√b)^|T|. All square roots cancel. For each resulting polynomial p of degree d the replay checks nonnegative coefficients of (1+z)^d p((1+2z)/(1+z)), sufficient for [1,2] including the endpoint. No numerical tolerance is used.
