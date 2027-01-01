# A short suffix can force a long decreasing step

Consider a binary table acting on the right, a target $q$ and an image $R=Qp$. Start with $T=R\cap z^{-1}\{q\}$. A return block $v$ satisfies $Rv\subseteq R$ and replaces $T$ by $R\cap v^{-1}T$. We require a strict decrease at each step and an empty final test.

**Result.** For infinitely many orders $n$, a complete, strongly connected, synchronizing table and two suffixes of length at most $n$ have the following properties on the very same image $R=Qa$.

* Starting with the first suffix, every strictly decreasing path to zero has a block of length $\Omega(n^{3/2})$.
* Starting with the second, the count falls by exactly one in each of $\Theta(\sqrt n)$ blocks of length at most $n$. These steps also give the requested decrement $\lceil |T|^2/n\rceil$.

The first conclusion persists if one **changes the initial prefix** while keeping the first suffix. For each fixed $C$, for all sufficiently large members of the family, it holds simultaneously for every $p$ with $|p|\le Cn$. The proof also covers changing images subject to the return condition below. The second suffix shows why this leaves the existential choice of both words open. The target itself has avoidance length $\Theta(n^{3/2})$.

## Two copies and two changed transitions

Use [the interval construction](../ramp/paper.tex) with chain length one. For a parameter $j$ the symbols below denote

$$
 m_j=4j^2,\quad B_j=4m_j-4j,\quad D_j=2B_j+j,\quad
 A_j=B_j+j-m_j,\quad F_j=2m_j-4j.
$$

The states are $q_j$ and the points $G_i^j,O_i^j$ of two rings of length $D_j$. The clock $b$ fixes $q_j$ and advances both rings. The gate $a$ sends $q_j$ to $G_0^j$, and $G_i^j$ to $O_0^j$ for $A_j\le i\le B_j$ and to $q_j$ otherwise. The first $m_j$ outer positions are the anchors. A gap of $j$ consecutive positions beginning at $B_j$ goes to $q_j$. On deleting that gap, a remaining position of compressed index $x$ goes to the anchor whose index is

$$
 \phi_j(x)\bmod m_j,\qquad
 \phi_j(x)=x+\min(8j,\lfloor\max(0,x-B_j+m_j)/j\rfloor).
$$

Write $H(u)=b^u a$. In particular $H(0)$ fixes the anchors and exchanges the two core states $q_j,G_0^j$ of each copy.

Take $k\ge12$, $r=11k-1$, and both copies $k,r$. Change just

$$
 G_{B_k}^k a=q_r,\qquad G_{A_r}^r a=q_k .
$$

Our target is $q_k$. The order is $n=\sum_{j=k,r}(64j^2-14j+1)\le8000k^2$. The gate image consists exactly of the two cores and both anchor lists. The changed transitions occur at endpoints of the active ranges. At the left endpoint the gap occupies the last $j$ positions in the anchor window. At the right endpoint it occupies the first $j$. Neither case requires the guard to supply anchor zero in the interval lemma, since the selected consecutive compressed positions never straddle the gap. The [endpoint proof](Channel.lean) verifies this strict version.

In either copy, starting with its two core states and a point in every interval of $d+1$ anchors, a block with $u\bmod D_j<F_j$ preserves the property. Any other block costs at least $F_j$ and preserves it with $d+1$ in place of $d$, provided $d<j$. Indeed an active window has all $j$ gap positions and therefore supplies $q_j$ even when its guard crosses to the other copy. The previous $q_j$ supplies the guard. The statement uses only paths staying in the copy. It follows that every word avoiding $q_k$ has length at least $kF_k$.

Both rings are reachable from the corresponding core and can return to it. The cross-edges give connectivity. To reset, first apply $a$. In the smaller copy, whenever an anchor $i$ is occupied, use $H((-i)\bmod m_k)H(B_k+1)$. This takes it to $q_k$ and keeps both core inputs in the core, strictly decreasing the number of occupied anchors. Then $H(B_k-1)H(B_k+1)$ takes the core to $q_k$. Use $aH(B_k)$ to transfer this point to $q_r$. No block here can transfer a point back since $B_k+1<A_r$. Clear the larger copy by the same procedure with parameter $r$ and stop after the core merger. The words that clear it never use $A_r$. See [Connectivity.lean](Connectivity.lean).

## What forces the long block

The first suffix is $z=aH(A_r)$. Its clock residue on the first ring is $u=12k^2+18k+15$, since $A_r=45D_k+u$. It satisfies $A_k<u<B_k$. On $R=Qa$ the exact test consists of

$$
 \{q_r\}\ \cup\ \{O_i^k:B_k-u\le i<B_k-u+k\}.
$$

In fact on the large side only $q_r$ goes through the changed guard. On the small side exactly the displayed interval feeds the gap. The leading $a$ fixes every anchor.

Take the first step removing the last large core member from the test. Denote the old and new tests by $T,U$ and the block by $v$. Since $|T|$ began at $k+1$ we have $|U|\le k$. If $|v|<(r-k)F_r$, start instead from $R\setminus U$. This still contains both large core points and meets every interval of $k+1$ large anchors. By the preceding invariant both core states are present after the last gate. A trailing clock run can only put the surviving guard at $G_0^r$, because $Rv\subseteq R$ and no other large guard is in $R$. Thus $(R\setminus U)v$ meets $T$, contradicting $U=R\cap v^{-1}T$. In fact [Barrier.lean](Barrier.lean) gives the sharper tradeoff $|v|+|U|F_r\ge rF_r$ at that step.

The bound is nonvacuous. First avoid $q_r$ by the large table's word $aH(2m_r)^r H(3m_r-r)$. The two positive exponents have residues $8k^2+34k+8$ and $12k^2+40k+13$ modulo $D_k$, neither equal to $B_k$. Hence no smaller-copy input reintroduces $q_r$ after the leading gate. Next use $H(2m_k)^k$ to leave the interval beginning at $m_k-3k$ of width $k$ empty on the small anchors, by the interval construction's explicit inverse calculation. Use $H(d)$ for the residue $0\le d<m_k$ translating that interval to the displayed small test, and append $a$ if needed to make this second part have an even number of gates. The large core is exchanged at every such gate and no large anchor enters it. Thus $q_r$ stays absent at the end and the combined return word clears the test in $O(n^{3/2})$ letters.

The **second suffix** is $H(3m_k-k)$. On the same image, prepending $H(2m_k)$ exactly $k$ times gives counts $k,k-1,\ldots,0$. None of these exponents can cross on the large side or hit the smaller modified guard. This is [Alternative.lean](Alternative.lean). In particular $aH(2m_k)^kH(3m_k-k)$ avoids $q_k$ in $2km_k+3m_k+2$ letters.

## Short prefixes and changing images

This strengthening is a written proof. A path may use images $R_i=Qp_i$ and blocks $v_i$ satisfying $R_{i+1}v_i\subseteq R_i$. The update is $T_{i+1}=R_{i+1}\cap v_i^{-1}T_i$. Fix the mixed suffix $z$ at the start. Put $J_i=\lfloor |p_i|/F_r\rfloor$. In each of these three cases, every strictly decreasing path to zero must contain a block of length at least $(r-9k)F_r$.

1. The image is fixed throughout and $J_0(J_0+1)\le7k-1$.
2. The images may vary, $p_0$ contains a gate, and $J_i(J_i+1)\le7k-1$ for every $i$.
3. The images may vary with any initial prefix, and $J_i(J_i+1)\le k-1$ for every $i$.

In case 1 use the same representative $p_i=p_0$ for the fixed image at every step. Since $n\le9F_r$ and $n=\Theta(k^2)$, even the last condition permits all prefixes of length up to a sufficiently small positive constant times $n^{5/4}$ for large $k$. In particular, the conclusion holds for any fixed linear allowance on the prefixes. The proof only uses that the sizes after the first step remain strictly below the initial size, so intermediate increases below that ceiling are also allowed.

### A local count of missing anchors

Write $M=m_r$. After the first gate all large anchors are present. After $j$ subsequent charged blocks, **any interval of length at most $r$ has at most $j(j+1)$ missing large anchors**. To see this, trace an interval backwards, using only the outer-to-anchor transitions. An uncharged block rotates the indices. For a charged block, take any $s$ disjoint intervals, each of length at most $r$. We can select predecessors for all but at most $s+1$ of their points, with distinct images, from at most $s+2$ disjoint input intervals, each still of length at most $r$.

Indeed, delete the physical gap from the window and use the increasing lifted labels. If the window misses the gap the list has $M$ entries and spans at least $M-1$ steps. Wrapping is allowed since the lift continues through the end of the tape with the same residues. If it meets the gap there are at least $M-r$ entries and the first $M-r$ are in the region of skips. They span at least $M-r-1+\lfloor(M-r-1)/r\rfloor\ge M-1$ steps. Restrict attention to the first turn of $M$ integer labels, including skipped labels. Cutting the desired intervals at the start of this turn creates at most one extra piece. In each piece at most one integer is skipped because steps of size two are separated by at least $r$ positions. The suppliers of each piece are consecutive in compressed order. Restoring the physical gap splits at most one of those supplier intervals. This proves the selection claim.

After tracing $i$ charged blocks backwards there are at most $1+2i$ pieces, so the total loss is at most $\sum_{i=0}^{j-1}(2+2i)=j(j+1)$. The chosen predecessors in the initial anchor list all exist. Additional inputs from either guard can only help.

### The first loss of a protected point

The mixed suffix has at most $8k+1$ predecessors on $Q$. Its small anchor interval does not contain zero. Each of its $k$ labels receives at most eight inputs under $a$, since the strictly increasing compressed tape labels lie in $[0,8m_k)$. The only large input is $q_r$. If $p_0$ has a gate, the small outer positions of $R_0$ all lie in some window of $m_k$ consecutive positions on the ring, after rotating the post-gate image. Their non-gap labels have lifted span at most $m_k-1+8k<2m_k$. Hence at most two of them have any given label, so $|T_0|\le2k+1$ in this case.

For a full image protect just $q_r$. For a prefix containing a gate, protect $q_r$ and the unique large guard $G_t^r$, where $t$ is the trailing clock residue. Indeed the large core survives by the interval invariant, and the only guard immediately after any gate has index zero. Since $q_r\in T_0$, there is a first transition after which the test contains no protected point. Denote the old image and test by $R,T$, the new ones by $R',U$, and the intervening block by $v$. Assume $|v|<(r-9k)F_r$.

If $R'$ comes from a prefix with a gate, undo its final rotation temporarily. The large anchor list has at most $J_{i+1}(J_{i+1}+1)$ holes per interval of length at most $r$. Removing $U$ loses at most $2k$ more points in cases 1 and 2, and at most $8k$ in case 3. In case 1 a gate in the common prefix is automatic here. Thus $R'\setminus U$ still has both large core points before rotating and meets every interval of $9k$ anchors. The pending rotation can add at most one charge to the count for $v$. The interval invariant starting at $9k-1$ therefore finishes with parameter at most $r-1$. In particular, the output contains $q_r$ and a large guard.

If $R'=Q$, then $|U|\le8k$ and $q_r\notin U$. If $v$ is a pure clock, $Qv=Q$ forces $R=Q$ and the surviving $q_r$ suffices. Otherwise any clocks before the first gate only permute the missing positions. At that gate the surviving $q_r$ supplies the guard, some inactive guard supplies $q_r$, and at most $8k$ large anchors are missing since they have distinct original suppliers. The remaining blocks again preserve $q_r$ and a large guard up to the final rotation.

In either case the required inclusion $R'v\subseteq R$ forces any final large guard to be the correct one if $R$ is a post-gate image with a trailing rotation. Thus $(R'\setminus U)v$ contains all the protected points of $R$ and meets $T$. This contradicts the definition of $U$. No incidence assumption on the small anchors after the first step was needed.

## Verification boundary

[Sizes.lean](Sizes.lean) verifies the parameter relation and the two trajectories on $Qa$, including the exact mixed test, the long-step lower bound of at least $kn$, the alternative descent, connectivity, synchronization, and the target's all-word lower and explicit upper bounds. The finite state type is the disjoint sum of the two original tables, with the same two letters. Labelling the second summand after the first identifies it with the integer rows of [check.py](check.py). The extension to short and varying prefixes and the matching single long return word are written arguments. The checker constructs both rows, verifies every clock edge, tests the two exceptional windows, checks the mixed test on all inputs and replays avoiding and reset words by powering the indicated transitions. It uses no sampling. In the numerical certificates the two exclusive prefix cutoffs accompany the lower bound for paths using those budgets. The larger cutoff applies to fixed images or a start after a gate. The smaller cutoff permits arbitrary changing images.

Run `sh replay.sh` from this directory with Lean 4.19.0 and Python 3.10 or later. Set `LEAN_BIN` to the executable path when necessary.
