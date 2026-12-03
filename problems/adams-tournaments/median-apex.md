# A sharp one-versus-two vertex boundary for longest-first descent

If deleting one vertex makes a tournament transitive, **every nearest transitive target is reachable by a shortest route that strictly decreases the triangle count at every step and never increases any other length count**. For two deleted vertices the longest-first rule can already increase the full count on eleven vertices, even when the order is optimal and has a single backward triangle. This leaves open a different choice of decreasing backward edge.

## All median orders with one exceptional vertex

Let w be the exceptional vertex and label the remaining chain by increasing rank. On each side of w a median order must list its chain vertices increasingly: sorting within that side reduces ordinary inversions without changing any incidence cost at w. Let b be the largest rank on the left and a the smallest on the right, assuming there is an inversion across w. Move b into its sorted position on the right. Its only possible new disagreement is with w. No ordinary inversion is created and every smaller right rank removes one. Thus a is the only smaller right rank. Dually b is the only larger left rank. Consequently there is only one ordinary inversion, b=a+1, and b,w,a occur consecutively. To prevent either move improving the cost, b must beat w and w must beat a. Both moves yield sorted insertions of the same cost.

This gives an exact enumeration of the median orders. Calculate the minimum cost among the gaps in the original chain for w. Take all gap insertions of minimum cost. Also take each order with the consecutive string b,w,a in place of a,b, whenever b=a+1, b → w → a, and the insertion gaps immediately before a and immediately after b both have minimum cost. The move argument proves necessity, and equality of the three costs proves sufficiency. For a sorted insertion all backward edges meet w. For the other orders the sole ordinary backward edge is ab and neither of its incidences with w is backward. Thus every median order has triangle-free backedge graph. Apply the [median longest-first argument](median-descent.md) along this fixed order: each flipped edge has no shortcut, strictly reduces triangles and preserves optimality until the target is reached.

For b exceptional vertices there is a useful weaker constraint. In any median order let I be the number of ordinary inversions. Sort all ordinary vertices in place, leaving the exceptional positions fixed. For exception j, if r ordinary positions precede it, let t_j be the number of their original occupants of chain rank above r. Exactly t_j occupants and t_j missing prefix members change side at j. Optimality implies I≤2Σt_j since sorting saves I ordinary disagreements and costs at most this many new exceptional disagreements. All t_j² pairs of a misplaced prefix occupant and a missing member are ordinary inversions. Hence I≤2b√I, giving I≤4b².

[Direct permutation check](median-apex.py) · [Transcript for every incidence through chain size six](median-apex.txt)

## Two exceptional vertices suffice to reverse the sign

For t≥2 use the order v, O₀, x, O₁,…,O_t, Y₁,Y₂, H₀,…,H_t, u. All edges point forward except u → v, u → x, x → v, u → O_i and H_i → v. The ordinary vertices between v and u form a transitive chain. The backward graph has just one triangle on v,x,u and u → v is uniquely longest.

For a cyclic derangement π of 1,…,t the following edge-disjoint directed triangles certify optimality, one per backward edge.

* (u,O_i,H_i) for all i;
* (H_i,v,O_π(i)) for i≥1, and (H₀,v,Y₁);
* (x,v,O₀), (u,x,Y₁), and (u,v,Y₂).

These include vertex-disjoint cycles (x,v,O₀) and (u,O₁,H₁), so at least two vertices must be deleted to make the example transitive.

An affected cycle is determined by a nonempty increasing subsequence of the interior chain. For gains its first vertex must lose to u and its last must beat v. For losses interchange u and v. Among paths ending in H, first vertices in O contribute equally. Starting at x contributes 2^(t+2) choices for the portion preceding H, while starting in Y contributes three on the loss side. Multiply their difference by the 2^(t+1)−1 nonempty H subsequences. Among paths ending before H, the only possible gain ends at x and optionally starts at O₀, giving two. A loss must end in Y. There are three nonempty Y choices and 3·2^t admissible prefix choices: among all subsets of O₀,x,O₁,…,O_t discard the 2^t subsets starting at x. The empty prefix is allowed. Thus the exact change is

$$
 (2^{t+2}-3)(2^{t+1}-1)+2-9\cdot2^t
 =8\cdot4^t-19\cdot2^t+5>0.
$$

At t=2 the order is eleven and the net increase is 57. The triangle count decreases by one (one shortcut and two returns). The forward edge O₀ → x has the return through v and no shortcut, so the tournament itself has strict total descent. The [enumerator](apex-median-obstruction.py) additionally checks all extreme-endpoint examples with transitive interior and exactly one backward triangle through order eleven: one four-valued letter per interior vertex records adjacency to the endpoints. Prefix and suffix inequalities prune only orders improved by moving an endpoint. A subset recurrence evaluates the exact median cost for survivors. No example through ten even gives a tie at that edge under these restrictions. [Exact counts](apex-median-obstruction.txt)

## Recounting arbitrary reversals with a small exceptional set

The [cycle counter](feedback-cycle-count.py) roots each cycle at its least exceptional vertex. Every cycle meets this set. Enumerate its ordered list of exceptional vertices up to rotation. Each gap in that list receives an increasing subsequence of ordinary vertices. Process ordinary vertices in order, leaving each unused or appending it to one gap. An empty gap can start only on an arc from its preceding exception. For a nonempty gap the state records whether its last vertex beats the following exception. At the end accept empty gaps with an actual direct arc, and nonempty gaps with a valid closing arc. Each assignment reconstructs one simple cycle uniquely. For fixed exceptional-set size b, the transfer uses at most 3^b states per exceptional word and a linear scan of the ordinary vertices. To test a reversal inside the ordinary chain, promote one endpoint to the exceptional set for that recount.

On the earlier [25-vertex obstruction](median-longest-obstruction.md), this independent method gives 258,042,831,772 cycles and **47 decreasing edges out of 300**. Choosing a backward edge with the largest decrease gives an explicit shortest route of 23 strictly decreasing reversals to the specified target. The initially increasing edge 24 → 0 eventually decreases the total when flipped at step twelve. The transcript lists remaining distance, edge tail and head, counts before and after, and signed change. [Full route](feedback-cycle-count.txt)

Run the three Python checkers in this directory and compare stdout to their respective transcripts. The cycle counter also checks its recurrence against direct least-vertex enumeration on four vertices.
