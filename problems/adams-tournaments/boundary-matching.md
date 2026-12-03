# Matching the ends of a transitive remainder

Delete a set X of b≥1 vertices from a strong tournament, leaving a forward chain of m vertices. Take a prefix and a disjoint suffix of the chain, using d vertices in total and leaving L=m−d in the middle. Suppose the exceptions can be matched to distinct prefix vertices they beat, and separately to distinct suffix vertices that beat them. Put

$$K_b=\sum_{i=0}^{b-1}1/i!,\qquad
 R=K_b(b+1)^d\left(\frac b{b+1}\right)^L.$$

If R<1, **at least 2b distinct reversals each strictly reduce the number of cycles of length at least j, simultaneously for every j from 3 through the full order**. In particular each reduces both the Hamilton count and the full count. The incidences in the middle of the chain and the tournament induced by X are arbitrary. The two matchings already give b vertex-disjoint triangles (one per exception with its two representatives), so the feedback vertex number is exactly b.

## Proof

Ensure that the first ordinary vertex belongs to the prefix matching: by strong connectivity some exception beats it, and if unused it can replace the representative assigned to that exception. Likewise include the last ordinary vertex in the suffix matching. Denote the two representatives of x by p_x,s_x, with x → p_x and s_x → x. The two windows are disjoint, so these give 2b distinct arcs.

Fix any cyclic order on X. In the gap from x to the next exception y put p_x first and s_y last. Put all remaining prefix vertices in the gap whose representative is the first chain vertex, and all remaining suffix vertices in the gap whose terminal representative is the last chain vertex. Read each gap in increasing order. These insertions preserve its two boundary arcs even if the two designated gaps coincide. Independently choose any subset of the middle and assign each selected vertex to any one of the b gaps, also in increasing order. All 2b marked arcs occur in **every** resulting cycle. Reading its exceptions and gaps recovers the cyclic order, selected subset and assignments, so the cycles are distinct up to rotation.

For a threshold j write k₀=max(0,j−b−d). Thus for each marked reversal the number lost above the threshold is at least
$$ (b-1)!\sum_{k=k_0}^{L}{L\choose k} b^k. $$

Now reverse x → p_x. A newly created cycle must use p_x → x; root it at x. If it visits r exceptions there are at most (b−1)!/(b−r)! choices of their ordered list. All visited ordinary vertices in a gap are increasing. The gap just before x ends at p_x and cannot use any middle vertex. Thus there are at most b−1 available gaps for each used middle vertex. Each of the d other ordinary vertices may be unused or assigned to one of at most b gaps. At least k₀ middle vertices are necessary to reach the threshold, even if all exceptions and both windows are used. This overcounts gains and gives the upper bound
$$ (b-1)!K_b(b+1)^d\sum_{k=k_0}^{L}{L\choose k}(b-1)^k .$$
The same upper bound holds for reversing s_x → x, since the gap just after x must start at s_x and cannot visit the middle. Empty choices use the convention 0⁰=1.

Divide the two sums. Their ratio is the mean of ((b−1)/b)^k under weights proportional to binom(L,k)b^k, conditioned on k≥k₀. Removing the lower k values cannot increase this mean since the summand decreases. The unconditioned mean is (b/(b+1))^L by the binomial theorem. Hence gains are at most R times losses, and the loss lower bound is positive even at Hamilton length.

## Consequences for searches

For fixed b, windows of combined size o(m) suffice for all large m whenever the matchings exist. More explicitly any fixed upper bound on d/m strictly below log(1+1/b)/(log(b+1)+log(1+1/b)) suffices eventually. Thus in a strong counterexample, whenever the numerical inequality holds, Hall's theorem forces a nonempty subset of exceptions with fewer distinct eligible neighbors than its size in at least one of the windows. This restriction complements the [bound on constant-signature runs](transitive-run-threshold.md).

There is also a regime with **unbounded feedback vertex number**. Give each chain–exception pair an independent uniformly random orientation, with arbitrary fixed internal orientations on X. Use the first b and last b chain vertices. With probability tending to one as b grows, both b-by-b incidence graphs have perfect matchings. For a single window Hall failure has probability at most
$$\sum_{s=1}^{b}{b\choose s}{b\choose s-1}2^{-s(b-s+1)}=o(1).$$
Indeed the summands are symmetric about (b+1)/2; in the lower half each is bounded by (b²·2^(−b/2))^s. With these windows all representatives are used and the constructed Hamilton cycle itself guarantees strong connectivity. For any fixed ε>0, m≥(2+ε)b² log b implies R<1 for all sufficiently large b: here d=2b, K_b<e and log(1+1/b)=(1+o(1))/b. Consequently this ensemble has, with probability tending to one, feedback vertex number exactly b and at least 2b common decreasing reversals. This is an assertion about the specified ensemble.

The [finite check](boundary-matching.py) supplies matched endpoints and generates arbitrary remaining incidences in two ways. It compares exact cycle counts at every threshold for every marked edge. The [counter](feedback-cycle-count.py) weights each used vertex by an integer base greater than every possible length count; its digits recover the counts by length without rounding. The unweighted total is checked separately. Run `python3 boundary-matching.py | diff - boundary-matching.txt`. [Transcript](boundary-matching.txt)

## When a whole-chain matching is deficient

There is also a one-sided version. Partition the b exceptions into g nonempty directed paths on exception vertices, with g≥1. For each path match its last vertex to a distinct early representative it beats, and match its first vertex to a distinct late representative beating it. Assume these choices include the first and last ordinary vertices. Write r_out for the maximum matching size of exception-to-ordinary arcs on the **whole chain**. If r_out=g, every one of the g marked prefix edges strictly decreases all upper tails provided
$$
2^b\frac{(b-1)!K_b}{(g-1)!}(b+1)^d\left(\frac{g}{g+1}\right)^L<1.
$$
Dually, if the maximum matching on ordinary-to-exception arcs has size g, the same test certifies the g suffix edges.

For losses, treat the prescribed exception paths as packets, cyclically order the g packets, and fill their g gaps exactly as above. This uses all b exceptions and yields the same lower bound with (g−1)! and g^k in place of (b−1)! and b^k. For gains after a prefix reversal, every nonempty ordinary gap supplies a distinct exception-to-ordinary arc at its beginning. These arcs are disjoint, and reversing the marked prefix edge can only remove an arc from that bipartite graph. At most g gaps are nonempty, and the gap ending at the marked prefix vertex is nonempty and contains no middle vertex. When g<b the identities of nonempty gaps need not be determined by the exception order alone. First specify the nonempty gaps among the at most b labeled gaps, in at most 2^b ways. The d window vertices still have at most (b+1)^d assignments in total. This accounts for the factor 2^b in the test; it can be omitted when g=b, or when the set of exceptions capable of starting a nonempty gap has exactly g members (their labels determine the possible gaps). After this choice, each middle vertex has at most g−1 free gap choices, and the previous upper-tail comparison proves the claim. For suffix reversals use the last arc of each nonempty gap instead. This form can apply even if an exception has no out-neighbor in the ordinary chain.
