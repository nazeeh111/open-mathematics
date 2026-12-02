# A sharp upper bound for a balanced cut at order eight

Split the men into groups A,B of four and the women into groups X,Y of four. Call AX and BY home quadrants and the other two away quadrants. Suppose every man ranks his home group of women first and every woman ranks her away group of men first. The four rankings within each of a person's groups are arbitrary. **The maximum number of stable matchings in this class is 268. If any of the four square quadrant markets has fewer than ten stable matchings, the whole profile has at most 260.**

There is also a test on an unrestricted profile. Take any maximal rotation-elimination chain from the men-optimal to the women-optimal matching. Suppose the groups can be chosen so the chain starts entirely at home, ends entirely away, and no participant returns home after leaving. Then the same upper bound of 268 applies to the original profile. This test needs just one such chain. It does not require a simultaneous switch or a round schedule.

## Counting matchings by the people who cross

In a complete strict market with k agents on one side and m≥k on the other, each stable matching covers the short side and matches the same subset on the long side. For the latter fact, if two stable matchings leave different agents unmatched, follow an alternating path in their union from an agent unmatched in the first. That agent prefers the second assignment. To prevent a block in the first matching, the next agent prefers the first assignment. Stability in the second then makes the following agent prefer the second assignment. The path must end on the long side at an agent unmatched in the second, contradicting this propagation. This is the one-to-one form of the rural hospitals theorem.

Write S for the women in X who receive away partners. In AX keep the women outside S and all four A-men. Unmatched A-men will go away and prefer every home woman. The deleted women prefer their away partner to every home man. Thus AX is exactly an unbalanced stable market and determines a unique set U of unmatched A-men for this S. In AY keep U and all Y-women. The men outside U have better home partners, and Y-women left unmatched in this market would prefer any A-man. This determines the women T matched away in Y. In BY keep the women outside T and all B-men, determining the B-men V who go away. Finally BX on V and all X-women must return exactly S. Each step is deterministic on participant sets. For compatible sets the number of global stable matchings is the product of the four local counts. Indeed the quadrants cover every possible blocking pair, and the agents omitted at each step prefer their actual group.

For a fixed s=|S| the compatible cycles are indexed injectively by the active subset in **each** quadrant: starting there and following the four deterministic maps recovers the whole cycle. Their matched long-side subsets are likewise distinct because those sets, or their complements, are the next inputs. The sizes of the four active short sides alternate between 4−s and s.

## Bounds in one quadrant

Let u be the count for the full 4-by-4 quadrant. For a three-person subset D on its short side let h(D) be its count against all four agents on the other side. Put G = sum_D h(D)^2. The following inequalities hold in either orientation.

* If u≤8 then G≤36. For each D the three matched long-side agents are fixed across all stable matchings. Restricting to them preserves each of those matchings, and the order-three maximum is 3.
* If u≥9 then u=10 and h(D)=2 for all four triples. To verify this, relabel the initial matching of an arbitrary maximal chain to the identity and normalize as in the [order-four proof](size-four.md). The normalized count dominates u. The exhaustive [deletion check](quadrant-small.py) finds exactly 48 of 1,859 histories with normalized count at least nine. Every one visits all 16 pairs, so normalization leaves the original lists unchanged. Both orientations of every one have the recorded triple counts.
* For active size two there are at most two stable matchings for each subset. If there are two, both members of that subset rank the same two long-side agents in their first two positions, since each short-side agent can receive either partner and each unmatched agent is available to block. Among compatible cycles, two distinct size-two inputs with count two cannot overlap: a shared short-side agent would force the same two long-side partners, violating output injectivity. Thus there are at most two doubled entries among the at most six compatible cycles for each quadrant.
* Size one gives count one because the short-side agent chooses a favorite. Empty markets have one empty matching.

The deletion script also checks the size-three maximum by exhaustive blocking-pair tests. Its expected output is 3, then 1,859, then the single signature `(10, 16, (2, 2, 2, 2)) 96` counting both orientations.

## Summing the five sizes

At s=0 and 4 the nonempty factors are the four full counts in two pairs. Together they contribute at most half the sum of the four u² by the arithmetic-geometric mean inequality. At s=1 and 3 the only factors above one are two triple counts per cycle. The same inequality and input injectivity give at most half the sum of the four G. At s=2, Hölder's inequality on the compatible cycles bounds their contribution by the product of the four fourth norms. Each fourth power sum is at most 2·16+4=36. Consequently the total is bounded by

    36 + (1/2) sum over quadrants (u² + G).

Each summand is at most 116: for u≤8 it is at most 64+36=100, and for u=10 it is 100+16=116. This gives 268, or 260 if any summand is at most 100. The [canonical order-eight witness](schedules/best.json) attains 268 with the high label bit defining the groups.

## Applying the cut to general rankings

Every stable partner is visited on any maximal chain. The men encounter partners in preference order and women in reverse preference order. Put each man's visited home women first, then unvisited home women, then visited away women and unvisited away women. For each woman use the analogous four lists with away first. Preserve the relative preference order inside each visited group. Every stable matching of the original profile remains stable. For a visited pair both endpoints compare it to their assigned partners exactly as before, by the one-way crossing assumption. An unvisited home pair cannot block because the woman ranks it below every visited partner. For an unvisited away pair the same is true of the man. The constructed rankings satisfy the quadrant theorem.

Thus any order-eight excess witness must resist this cut on every maximal chain. A sufficient obstruction to a cut is an odd cycle in the relative permutation of its two endpoint matchings: following that permutation would have to alternate group labels. Other obstructions may occur along the intermediate exchanges. The existence of a suitable cut for all potential extremizers is open.

## Every nontrivial two-group cut at order eight

The two groups on each shore may have **arbitrary nonzero sizes**, even when the two home quadrants are rectangular. Let a=|A| and x=|X|, with 1≤a,x≤7. In every quadrant retain all partners on the long side but only the active participants on the short side, as in the cycle decomposition above. If s women in X receive away partners, the successive active sizes in AX, AY, BY, BX are x−s, u=a−x+s, 8−a−s, s. For example, matching x−s home women uses x−s men of A, leaving precisely u eligible to go away. Feasibility is exactly the size range max(0,x−a)≤s≤min(x,8−a), with additional compatibility enforced by the four deterministic maps. Here “short” refers to the size of the retained set in the unbalanced market, regardless of original quadrant dimensions.

For each fixed s the number of compatible cycles is at most the minimum of the numbers of ways to choose its four input sets. Fixed-set invariance bounds each quadrant's multiplicity with k active short-side participants by M(k), by restriction to its k occupied long-side partners. Consequently the total is at most the sum, over feasible s, of

    min{C(x,s), C(a,u), C(8−x,u), C(8−a,s)} M(x−s) M(u) M(8−a−s) M(s).

Using 1,1,2,3,10,16,48 as bounds for sizes zero through six and 201 for size seven, every size pattern except a=x=4 gives at most **249**. The 201 bound follows by applying the finite-degree estimate to seven people per shore, each having at most seven partners. The [integer replay](group-cuts.py) verifies all 49 entries. For a=x=4 the sharper argument above gives 268. The small-size inputs and their sources are recorded in the [finite degree calculation](cut-ranges.md). In particular the order-six input uses the reported certificate proof of 48.

For an unrestricted profile it suffices that along one maximal chain, each participant's visited partners occur first at home and then away, allowing either segment to be empty. The same completion of the four rankings used above preserves all original stable matchings; the endpoint matchings need not lie entirely in one kind of quadrant. Therefore every order-eight excess witness must fail this condition for **all** nontrivial group choices and all maximal chains. The visited partner order for each individual is fixed by the original preferences. This condition can equivalently be tested on those lists.

The connected 250-matching Latin example illustrates the gap in a proposed universal cut argument. An unequal size pattern is excluded by the 249 bound. In a balanced cut all pairs are visited, so each man would have his four home partners in the first four rounds. Their graph would be disconnected, contrary to the [verified connected example](latin-connected.md).

The [cut tester](group-cut-test.py) accepts JSON rankings, enumerates the stable matchings and checks the resulting partner lists. For each nonconstant split of the women, a man's chronological color sequence with two changes makes that split impossible; with one change it forces the man's group. For a woman, consecutive male labels obey implications in one direction determined by her group. Closing the forced labels and one candidate seed under those implications tests existence of a nonconstant compatible split. Swapping both color names permits fixing the first woman's color. On the archived canonical witness the code returns the high-bit split, and on the connected 250 example it finds no cut.
