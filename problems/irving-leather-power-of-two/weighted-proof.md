# Increasing weights on antichains

Let P be the poset of events in any cyclic exchange history with no repeated partner. Events are ordered by transitive closure of the order on each man's chain. All bounds below apply to these orders. Let A(P,x) count antichains with weight x per member, including the empty set. Each ideal corresponds to the antichain of minimal excluded events.

**Claim.** On eight men,
\[
 A(P,x)\le 1+28x+114x^2+100x^3+25x^4\qquad (x\ge1).
\]
Moreover, the maximizing profiles for the ordinary stable marriage problem at order eight are exactly the [six Latin classes](latin-maximizers.md). Here is the argument, including the finite dependencies.

## A stricter middle-rank calculation

Run the [marked interval proof](marked-cut.md) at target 268. The [modified join](marked-join.py) uses two changes of cut. The amount 16 subtracted when joining two marked counts is unchanged.

* A side of rank three, cost 12 or 14 and coefficients six and three on complementary groups A and B, opposite a shared three on B, allows the same advance toward B as in the original recut. Both B groups are disjoint pairs of swaps, by the four-person masks. At the new cut the first marked side has a six on A and a six on B. Indeed the two B rounds of prior swaps are available in reverse, and the A prefix on its own men is unchanged. The extra event at cost 14 may be placed after these prefixes in the outward word. These two coefficients exhaust all their local edges and use all men. There are no positive mixed bins within that side, and the opposite side cannot use either bin. Thus the mixed term is zero. If c is the old cost and q the opposite rank, the new upper bound is B4(c+12) + B(q−1,52−c) − 16. The code checks q in {3,4} in all these rows.
* Move one step toward a six on a rank-three side opposite rank two. On that group A there are now two disjoint local swaps in each direction. They use all eight local edges in total. Thus the A coefficients are both three, and each uses all four A men. The complementary group B keeps both of its original coefficients. The head change affected only A, so the initial events supported just on B in either direction are unchanged. Distinct two-unit causal supports in one direction cannot share a man. Consequently the entire mixed term is three times the sum of the old B coefficients. With a on the rank-three side and b on the rank-two side, test B2(a+4) + B3(b+12) − 16 plus this term. Use this change only when that sum is below 268.

The remaining 63 grouped tests use the original search with lower reporting floors. This bounds ranks five through eight by 267. No claim about attaining 267 is needed. Lower ranks and ranks nine through eleven were already below 268. At rank twelve, all 28 events are swaps and all 64 partnerships are visited. The [unquotiented rank-twelve run](rank-polynomial.txt) enumerates antichains by always choosing the largest remaining event and deleting its predecessors. Each of the four polynomials is coefficientwise bounded by the one in the claim. Equality requires 25 full swap cuts. The [maximum-cuts proof](maximum-cuts.md) then forces seven parallel layers, so every maximizing profile has complementary ranks. Since no partnership is missing, its rankings are forced by the history even before normalization. Apply the Latin classification.

## Six-man link inequality

Write a,b,c for the counts of singletons, pairs and triples in a history on at most six men, padding by isolated couples. If c=0, then 2b ≤ 3a. If c>0, then
\[
                   2b\le3(a+c-2).
\]
The following proof only needs the four-person local mask enumeration.

For width at most two and at least two events, split into two nonempty chains. The matrix of incomparable pairs between them has consecutive ones in each row and column. Two consecutive rows overlap in at most two columns. Otherwise the convex hulls of a two-chain and a three-chain are mutually incomparable and need at least three and four men respectively. Indeed one cannot repeat a two-man exchange, and three events on three men would have to be three swaps with every man seeing every woman. Their final derangement would have even parity. Convex hulls can be run consecutively with their own men and women. Thus with chain lengths u and v there are at most v+2(u−1) incomparable pairs, and symmetrically u+2(v−1), giving b ≤ 3a/2−2.

Triples are full cuts of three swaps, totally ordered since two disjoint advances require eight men. Split the history into overlapping pieces at all these cuts, retaining the marks in both pieces. At a cut every other event is comparable with at least two marks on its side. Indeed an event confined causally to one mark would have to start by repeating that swap. Hence events strictly on opposite sides are comparable via a common mark. Each antichain belongs to at least one of the two overlapping pieces, and the overlap consists just of the marks. The expression 2b−3(a+c−2) is additive under this gluing, since it vanishes on three independent swaps.

For an exterior piece, keep its three marks first, followed by m events of width at most two. Let L count the later events with exactly two causal units and u their total number of incomparable pairs among the m events. Then a=3+m, b=3+L+u, c=1. In one pair of units, two or more events require all four men. On three men one has a forbidden intact pair, and after exchanging either member with the third man no further move stays fresh. Different two-unit groups have disjoint actors. Within one group two incomparable events would give an intermediate full cut by keeping the unused mark. Thus L≤3 by the four-person calculation, since a single local chain of four outward events on four men is impossible. Three distinct singleton groups would themselves form a cut. If L=3, the three events form a chain using four men. Its first event precedes every other event after the marks. The two remaining men cannot move on their own, and the three-event chain is an ideal touching all four of its men. For L≤2 the width-two estimate gives L+u≤3m/2 (m=0,1 directly). For L=3 apply that estimate after deleting the unique minimum. This proves the inequality for an exterior piece.

In a piece between consecutive cuts, if one mark is shared it is isolated and the other four men have exactly two incomparable pairs of events (the two local cuts). If there are l events on these four men, then a=l+1, b=l+2 and c=2, as required. Otherwise let m count events strictly between the two cuts. Write L,R for the counts of events comparable with just two marks at the respective ends, including events from the other cut. Let D count incomparable pairs between opposite marks, and u the incomparable pairs among the m inner events. Now
\[
            b=6+L+R-D+u,\qquad a=6+m,\quad c=2 .
\]
If m=0, then L=R=D≤3. For m>0 the same argument as for exterior pieces gives L,R≤3. Three disjoint singleton groups would form the opposite cut and exhaust this piece, forcing m=0. If m=1 then L,R≤2 because the chain cannot include two members of the opposite cut. For m≥2 and L+R≤5 the width-two estimate on u suffices. Otherwise L=R=3, so the first inner event precedes all others. Deleting it gives u≤3m/2−3 for m≥3 and u=0 for m=2. This proves the link inequality.

## From links to the polynomial

Let t,u,v,w count the antichains of cardinalities one through four on eight men. The events incomparable with a given event form a convex history on at most six men. The three link counts sum over the vertices to 2u,3v,4w, respectively. At rank r a maximal chain of full cuts uses at least d=4+2r distinct swap events. Each of these has a triple in its link. In the absence of cuts put d=0. Summing the link inequalities gives
\[
                     v\le u+2w-d.
\]
For rank r the number w is at most 2r+1. Equality forces r divisible by four. Indeed the graph of incomparabilities of the join-irreducibles has degree at most two and is bipartite, as in the [cut-count proof](maximum-cuts.md). Equality requires all components to be four-cycles. For r=8, w=17 there are two successive grids, each made of two independent two-step advances on disjoint groups of four men. Each group uses eight changes, by the four-man participation budget including the last mark. At the common corner both outward sides have two complementary sixes. Their mixed term vanishes because there is no local edge left for the opposite side. The rank-four budget rows bound the total by 266.

If any event has length l at least six, splitting by inclusion leaves two histories of costs at most 56−l apiece and of sum at most 56−l+(8−l)(7−l). The doubled part is the incomparable subhistory on at most 8−l men. The budget table bounds the sum of counts by 258. In every other case total cost is at most 5t−3d. Hence above 258 ideals one needs 5t−3d ≥ 54.

For a mass ceiling M, lower bound T on t, and upper bound W on w, put V=floor((M−1−T+W−d)/2) and U=M−1−T−V−W. It follows that v≤V and
\[
 A(P,x)\le 1+Tx+Ux^2+Vx^3+Wx^4
\]
for x≥1. To see the monotonicity, write the polynomial as 1 plus the nonempty mass times x², minus t x(x−1), plus v x²(x−1) and w x²(x²−1). Subtract the bound from the target, divide by x and substitute x=1+h. The [integer check](polynomial.py) verifies positivity for h≥0 by a quadratic discriminant or by nonnegative coefficients, separately for every rank and cost class.

## Doubling and iteration

Replace every man and woman by two copies. At every visited partnership insert an exchange between the two copies of its man. Every original exchange of length r is carried out on the two tracks, once for each copy index, using the current partners at those positions. Allow any wiring in which each of the two disjoint r-cycles projects bijectively to the same directed base cycle. This preserves the precedence relations between successive pairs of lifted events. Each copy sees both copies of every visited partner once. No return is preserved. Use chronological and reverse chronological rankings, appending missing partners last.

For a fixed ideal of the new history mark the original events whose two copies are included. They form an ideal I. Only minimal events outside I can be partially executed since each intervening two-copy switch requires both predecessors on its wire. Conversely the n current partnerships of I give n switches whose choices are free except where a partial event needs both copies ready. Count ideals with weight x per minimal excluded event. The free switches give the baseline (1+x)^n. For a minimal event of length r, if all r incoming switches are chosen, two original copies are exposed. Replace the baseline term 1 by x² when neither copy is taken and add 2x when exactly one is taken. No outgoing switch becomes exposed after a single copy. These disjoint corrections yield the exact identity
\[
 A(DP,x)=(1+x)^n\sum_{B\ {\rm antichain\ in}\ P}
             \prod_{e\in B}\left(1+\frac{x^2+2x-1}{(1+x)^{|e|}}\right).
\]
For x≥1 every factor is at most y=2−2/(1+x)², with equality for swaps. Doubling the canonical history gives the next canonical history. Thus a polynomial bound on the whole ray x≥1 propagates under any number of doublings. In particular it applies at x=1 to every iterated double of every order-eight history, without a Latin or synchronization condition on the base. Any deficit strict throughout the ray persists. No proof that every extremizer is a double is known here.

At x=√3 the transformation is stationary, and the canonical value at order n is (1+√3)^(n−1). If an all-swap history at a power of two beats this value, it gives an ordinary counterexample after finitely many doublings. Indeed the iterates of 1 increase to √3 (solve the fixed-point equation on [1,2]). Continuity and cancellation of the common factors give the claim. The all-swap requirement ensures exact transfer. The [substitution theorem](substitution.md) gives a broader family where arbitrary wirings and longer cycles are allowed.
