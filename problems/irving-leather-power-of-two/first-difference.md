# The first differing coefficient at every power of two

Let P be a history of cyclic exchanges on n couples, no man visiting a previous partner. Order events by the transitive closure of their chronological order on each man's chain. Write

    Z(P;q) = sum over ideals I of q^(sum of event lengths in I).

Call a history hierarchical if it belongs to H_k in [the lattice classification](canonical-lattice.md), allowing all linear extensions. Its order n is 2^k. It uses every partnership and consists of swaps. Write Z_n for its polynomial. It is independent of wiring by the common event order, or by the recursion below. Let

    c_s = 2(s²−1)/3,    p_s = 2c_s+2,

for powers of two s, so c_(2s) = 4c_s+2 = 2p_s−2.

**Theorem.** Unless P is hierarchical, in the first degree at which Z(P;q) differs from Z_n, its coefficient is smaller, and this degree is at most c_n. Agreement through c_s forces a hierarchical prefix on disjoint s-blocks whenever s divides n. The threshold c_n is best possible for n≥2.

For a strict complete profile, form the polynomial with one term per stable matching, grading it by the sum of the men's ordinary partner ranks, with zero for first choice. The same first-difference theorem holds, with equality precisely for the hierarchical profiles. In particular the conjectured profiles uniquely maximize the coefficient list in lexicographic order, reading from the constant term upwards (allowing the distinct hierarchical profiles).

## Boundary identities

In a hierarchical block of size s let L_s(R) be the polynomial on ideals that include every event incident with a man of R. It depends only on the positions of R in the tree. L_s(empty)=Z_s, and on a nonempty R the two final children are independent subject to the restriction on their respective subsets, with the early halves and the middle swaps forced. Indeed, the past of the last event on a man in a saturated child involves all its men, by tracing each woman he met to her initial owner in the child. Thus when R meets just one final child, *all* middle swaps are still forced, since each has a man in that child. For size two the sole swap is forced directly. Consequently

    L_s(R) = q^(s²/2) L_(s/2)(R_left) L_(s/2)(R_right)    (s≥2, R nonempty).

In particular, the least exponent of L_s(R) is the sum of |V|²/2 over the nonsingleton tree nodes V meeting R, with coefficient one. For one man this is c_s. Adding a man whose smallest common node with the first has size 2h increases the least exponent by c_h. For nonempty R contained in one h-node,

    L_s(R) = C_(s,h) L_h(R),  C_(s,h) = q^(c_s−c_h) product of Z_d for d=h,2h,...,s/2.

This also proves independence from wiring inductively. In a complete hierarchical size s, the terms of Z_s other than full completion result from compatible choices on each side of its middle swaps. For the terminal part with selected support restricted to R, its polynomial equals q^(s(s−1)) L_s(R^c;1/q) by time reversal, so is determined recursively on proper subsets. Explicitly, let K_h(S)=q^(h(h−1)) L_h(S^c;1/q). For 2h men, identify the two h-halves via their crossing isomorphism. Choosing a set S of the crossing swaps gives

    Z_(2h) = sum over S of q^(2|S|) L_h(S)^2 K_h(S)^2.

The proper-set recursion and the full-set endpoint give a second proof of independence from the wiring.

## Induction

Induct on n. The case n=1 has no event. In a given history let s progress through 1,2,4,...,n/2. Suppose we have obtained, up to commuting disjoint events, a prefix consisting of complete hierarchical blocks of size s. At s=1 this is vacuous. Compare with the standard history taking the same initial blocks, pairing them arbitrarily by tree isomorphisms at the next transition. There are N=n/s blocks in the prefix. In any ideal the contribution avoiding the suffix altogether is Z_s^N.

Any first event in the suffix uses at least two blocks, since all within-block partners have been seen. To use it one must include its past inside the prefix. The least possible degree is p_s. Equality at this degree requires one suffix swap and the unique least prefix ideal on its two men. Thus after subtracting Z_s^N the coefficient at p_s counts minimal suffix swaps. It is at most n/2, as in the standard history. A deficit proves strict comparison. Otherwise they form a perfect matching f, and we move them to the start of the suffix. Denote what remains by T. Every event of T requires at least one swap of f.

### Alignment within one transition

Let h progress through 1,2,...,s by doubling. Suppose f pairs whole h-nodes of the initial trees by isomorphisms (automatic at h=1). Call each matched pair of h-nodes a component. Its two nodes lie in different s-blocks. An ideal may select an arbitrary subset of the swaps of f, but every active man of T must have his own swap selected.

Let D be one component. Let T[D] consist of those events whose entire past in T, including the event itself, uses only men of D. This is a downset, so these events can be run first. After the selected transition f they split into independent histories on the two h-nodes. A return to a woman of one's own s-block is forbidden, and the two sets of women have been exchanged. Define P_D of size 2h to consist of the final h-round slots of those two early h-nodes (each a complete hierarchical history of size h), their h swaps of f and T[D]. It is a no-return history. For an ideal selecting swaps of f in just this component, nonemptily, its total generating polynomial, summed over all such ideals, is

    Z_s^(N−2) C_(s,h)² (Z(P_D;q)−Z_h²).                                    (1)

To see this, fix the chosen swaps and impose the two nonempty sets of required men in the early blocks. The two L-functions give precisely the factors C times the local L-functions. All other early blocks are unrestricted. The same restriction on allowed men applies to T[D] and to the original T. Indeed every predecessor in T of a selected event must itself be selected. The subtraction excludes the case of no chosen local swap. The standard history has the same number of components, each contributing (1) with P_D hierarchical. A proper h-node pair inside the standard transition runs for h more rounds on its two exchanged sets of women. Any later use of a new actor outside D requires that actor's own transition swap.

Any ideal selecting swaps in at least two components has degree at least

    b = p_s + p_h.

Indeed select two such swaps. The first forces cost p_s. The second needs two new h-nodes. Its new men require at least c_h apiece in the prefix, whether in a previously touched s-block or in a fresh one, and the swap costs two. If h<s, equality needs the same two s-blocks and sibling h-nodes on each side, by the least-exponent formula. It also needs precisely those two swaps, their least prefix ideal and no event of T.

If 2h<n, induction compares each P_D with the hierarchy. In case of a deficit, the first strict one in (1) occurs by degree

    2(c_s−c_h)+c_(2h) = b−2.

The common factor has positive leading coefficient. At the earliest such degree, deficits cannot cancel, and multi-component choices have not entered. Since b−2≤c_(2s), this proves the desired comparison. Otherwise all P_D are hierarchical.

For h<s now compare at degree b. Contributions with no active component or with one agree identically. Equality cases involving two components are counted by h² for each pair of components that connects sibling nodes on both sides. Each component has at most one such mate. The standard history has all of them paired. Equality therefore forces all mates, and f identifies whole 2h-nodes by tree isomorphisms. This justifies proceeding to 2h.

When h=s and 2s<n, equality of all the local histories gives the desired prefix of disjoint size-2s blocks. Indeed the T[D] are disjoint downsets whose union can run first, and the resulting histories exhaust all edges within the new blocks. Continue to the next value of s.

### Final transition

Only 2h=n is left, so h=s and N=2. If s=1 the transition already exhausts the history. Otherwise f is an isomorphism between the two s-blocks. The rest consists of two independent histories U,V of size s. The preceding test at h=s/2 gave hierarchical P_D for both of those smaller components. Thus each of U,V has two complete hierarchical s/2 prefixes on the designated children, with the correct subtrees. Indeed the earlier children of a hierarchical size-s history can be read from the first s/2 rounds as components of the visit graph, and the same holds recursively. This identifies its late subtrees by the same tree. The histories in each smaller P_D already fill all possible local edges.

Selecting even one event in U or V beyond these prefixes needs every swap of f. The first event beyond a prefix must meet both children, whose preceding histories are saturated. Its past therefore uses every man on that side. Consequently all contributions with a proper subset of f selected agree with the standard history. With all f selected both early blocks are forced and the contribution is

    q^(2s²) Z(U;q) Z(V;q).

Induction applies to U,V. A first deficit occurs by 2s²+c_s=c_(2s). Equality makes both hierarchical and identifies their trees with the existing children already forced, so P itself is hierarchical. This finishes the induction. At any s, if all coefficients through c_(2s) agree, no deficit in that phase was possible. This proves the prefix conclusion for histories.

For sharpness, drop one final swap of the canonical history. The lost ideals are exactly the ones containing that swap. Their first degree is c_n by the one-man formula. The shortened history is realized by complete lists giving visited partners first, so sharpness holds also for ranks in profiles.

## Return to the actual preferences

Every stable matching determines an ideal of the history by the rotation theorem and relaxation to the order generated by shared men. For each man, his position on the visited list is at most his actual zero-based preference rank. Thus one passes from the ideal polynomial to the profile polynomial by deleting some terms and shifting others to the right. This can only decrease the first changed coefficient. For a nonhierarchical history the deficit through c_n remains strict, possibly at an earlier degree. A hierarchical one uses every partnership, leaves no rankings unspecified and has the full ideal set by the history correspondence.

Even without a bound on the later coefficients this proves strict superiority over each nonhierarchical profile at 0<q<1/n!, using the factorial bound for the total of competing coefficients. This interval is only an initial consequence. Lexicographic dominance does not by itself prove the value at q=1.
Agreement through c_s on actual ranks implies the prefix conclusion for every rotation history. Each principal ideal of an event in the initial s-blocks lies within the principal ideal of the last local event of one of its men. This latter ideal costs c_s by the formula for one man. None of these ideals can be deleted or shifted, so their unions give a product of the whole prefix lattices in the actual order. In particular the men's first s choices coincide with their chronological lists in the blocks. This does not prescribe the ordinary ranks on the women's lists outside their visited order. For s=1 equality of the constant term suffices.
