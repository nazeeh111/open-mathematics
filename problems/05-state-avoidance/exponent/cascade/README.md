# A failure of bounded decreasing blocks in binary state avoidance

A word acts from left to right on the states of a deterministic automaton. Write $Qw$ for the set of possible final states, allowing every start. Fix a target $q$. To avoid it we need $q\notin Qw$.

One proposed proof of a three-halves upper bound would choose a short prefix and a short suffix, then prepend short blocks to the suffix. At each step the number of surviving predecessors of the target would fall. The following construction rules out a quantitative version of this strategy, even with both words chosen after seeing the table.

**Theorem.** Fix constants $C\ge1$ and $c>0$. On all sufficiently large members of an explicit infinite family of complete, strongly connected, synchronizing binary automata, the following choices are impossible.

* Start with a suffix $z_0$ and take images $R_i=Qp_i$ for $0\le i\le h$. Choose blocks $v_i$ for $0\le i<h$. Each of $z_0,p_i,v_i$ has length at most $Cn$, where $n=|Q|$.
* Require $R_{i+1}v_i\subseteq R_i$ and put $z_{i+1}=v_i z_i$. Let $k_i$ count the points $x\in R_i$ with $xz_i=q$.
* End with $k_h=0$ and at each positive step require $k_i-k_{i+1}\ge\lceil c k_i^2/n\rceil$.

This includes a fixed image with a fixed prefix. If $R_0\ne Q$, even a strictly decreasing sequence to zero with no quantitative rate is impossible. The theorem leaves open the unrestricted exponent. A word can avoid the target while its predecessor counts increase substantially.

The obstruction uses two rings of possible predecessors. Removing one point of the first ring can create an interval of predecessors on the second. These intervals may be processed simultaneously. We count their contributions at **all** the cuts before the gates that created them.

## The table

Take an integer $p\ge2$. Put

$$
 m=64p^3,\quad D=8m,\quad M=m+p,\quad R=9p^2,\quad A=4m+R,\quad B=4m,\quad E=11m/2 .
$$

There are $n=1+3D\le25m$ states, namely $q$ and the three rings $G_i,X_i,Y_i$ with indices modulo $D$. The clock $b$ fixes $q$ and adds one on each ring. The gate $a$ sends $q$ to $G_0$. It sends $G_u$ to $X_0$ for $3m\le u<B$, to $Y_0$ for $u=B$, and to $q$ elsewhere. Call $3m\le u\le B$ active. Ring indices in comparisons always use representatives from $0$ to $D-1$.

The first $M$ positions on $X$ and the first $A$ on $Y$ are their anchors. Each ring has a gap. Delete it to number the remaining positions in order starting at zero. Thus the compressed index $x$ of a position $i$ is $i$ before the gap and $i$ minus the gap length after it.

On $X$, the gap $[B,B+p)$ goes to $q$. On the rest the gate sends a position with compressed index $x$ to anchor $X_{\phi(x)\bmod M}$, where

$$
 s=m/(4p),\qquad
 \phi(x)=x+\min(9p,\lfloor\max(0,x-3m)/s\rfloor).
$$

At the $j$th jump of size two, the integer label $3m+j(s+1)-1$ is skipped. Write $d_j$ for its residue modulo $M$ for $1\le j\le9p$.

On $Y$, the gap $[E,E+R)$ consists of $9p$ consecutive intervals

$$
 J_j=[E+(j-1)p,E+jp),\qquad 1\le j\le9p .
$$

The interval $J_j$ goes to $X_{d_j}$. The other positions go to $Y_{\psi(x)\bmod A}$, with

$$
 L=E-(R+1)p,\qquad
 \psi(x)=x+\min(3R,\lfloor\max(0,x-L)/p\rfloor).
$$

Every anchor is fixed by $a$. Its image $Q a$ consists of the anchors, $q$ and $G_0$. Call the last two points the core. Write $H(e)=b^e a$ and $u=e\bmod D$. A block is charged if $u\ge m$. Each charged block costs at least $m$ letters. For $u<m$ both anchor lists just rotate by $u$ and the two core points exchange. In particular $m+A<L$.

**Connectivity and reset.** The target reaches the guard ring and both anchor rings, and both gaps give a path back to it. After $a$, rotate an occupied $Y$ anchor to index zero by uncharged blocks and apply $H(E)$. At least one such anchor is removed and no other ring feeds $Y$ in these blocks. Repeat until none remain. On $X$ rotate one occupied anchor to zero and apply $H(B+1)$. These operations keep both core inputs in the core, introduce no $Y$ and strictly decrease the number of occupied $X$ anchors. Finally $H(B-1)H(B+1)$ takes the core to $q$. Any desired rotation can be written as a sum of rotations smaller than $m$.

## The two window properties

The $X$ anchors read the window of $M$ consecutive positions starting at $u$, and the $Y$ anchors read $A$ positions starting there. All intervals of anchor indices below are cyclic.

1. Every $X$ anchor with **no** supplier among the $X$ anchors under $H(e)$ equals some $X_{d_j}$. Whenever any such point is missing, the $Y$ window contains *all* of $[E,E+R)$.
2. On either ring, start with all its anchors and follow only paths staying among that ring's anchors at block boundaries. After any number of blocks with $t$ charges, every interval of at most $p$ anchors has at most $t(t+1)$ missing positions.

For both statements delete the gap and use the increasing integer labels. The values at the ends of the compressed rings are $\phi(D-p)=8M$ and $\psi(D-R)=2A$. Hence the lifts continue through a wrap with the correct residues. The wrapped part is still in the region of unit steps. A wrapping window may meet the gap before it wraps. After wrapping its indices are below $M<3m$ or $A<L$, respectively.

On a ring with $W$ anchors, the compressed window spans at least $W-1$ steps in the lift. Without a gap this follows from the $W$ entries. If the $X$ window meets its gap, the first compressed index is at least $3m-p+1$ and at most $B$. The first $m$ compressed entries contain at least $p$ jumps, since their last index is at least $3m-p+m$ and the cap is beyond $B+m$. For $Y$, if the first compressed index is at most $L$, the window meeting its gap contains index $E-1$ and hence at least $R$ jumps. Otherwise its first index is at most $E$, and the first $4m$ compressed entries reach at least $E+Rp$, gaining at least $R$ jumps. This proves the span claim.

Only skipped labels can therefore be missing. An $X$ window with a skip or a gap must start between $3m-M$ and $3m+9ps+p$, so $u\le E$ and $u+A\ge E+R$. This proves property 1.

For property 2 select suppliers backwards for a union of $l$ disjoint intervals of lengths at most $p$. Use the first turn of $W$ integer labels starting at the first lifted value. Splitting the intervals at the start of that turn gives at most $l+1$ pieces. At most one integer in each piece is skipped, since the jumps are spaced at least $p$ apart. The suppliers of each piece form an interval in the compressed window. Restoring the gap splits at most one such interval. We have selected distinct suppliers of distinct outputs, losing at most $l+1$ points and using at most $l+2$ disjoint input intervals, each of length at most $p$. Uncharged rotations lose nothing and do not increase the number of intervals. Starting with one interval, after $i$ backwards charges there are at most $1+2i$ pieces, so the total loss is at most $\sum_{i<t}(2+2i)=t(t+1)$.

In particular the core survives whenever $t(t+1)<p$. The old $q$ supplies $G_0$ at the next gate. If its guard fails to supply $q$, the entire gap on $X$ is in the window and is hit by property 2. This induction works starting at $Qa$ as well as at the full set. A trailing clock run of residue $\theta$ then gives $q$ and $G_\theta$. After any gate the only possible guard index is zero.

## What a short suffix can see

For each fixed $K$, any suffix $z$ of length at most $Kn$ on an image $Qw$ has either at least $m$ predecessors of $q$ or $O_K(p)$ of them. If $w$ contains a gate only the second alternative occurs.

First work on $Qa$, allowing an additional initial rotation of length less than $D$. Trace the test backwards through the blocks. There are at most $25K+8$ charged blocks. Uncharged blocks rotate the two lists. Inverting a charged block on $X$ moves each index, apart from a common translation, by at most $10p$ in cyclic distance. This follows by writing a physical index of the window as $u+i$, using the continued lift on a wrap. The lift differs from $u+i$ by at most $10p$ after gap deletion. The gap itself contributes at most one new interval of length $p$ when $q$ is tested. Consequently the tested $X$ positions are covered by $O_K(1)$ intervals of length $O_K(p)$. These intervals together meet only $O_K(1)$ of the $d_j$ counted with repetitions, because the integer labels are spaced by $s+1$ over a bounded number of turns. On $Y$, inverting one charged block at most doubles the number previously tested there and adds at most $p$ points per such $j$. Indeed each $Y$ label occurs twice at most on the whole physical ring. The resulting total is $O_K(p)$. This also covers every image with a gate by using its trailing rotation.

For the full set a pure clock has just one predecessor. Otherwise ignore the leading clocks, which permute the full set. Apply the preceding count after the first gate. Each $X$ anchor then has at most eight suppliers on the raw $X$ ring and at most $p$ more on $Y$ per relevant $j$. Each $Y$ anchor has at most two on $Y$. The guard position at $B$ and $q$ add at most two points. The only other contributions come from the $m$ guards sent to $X_0$ or the $7m-1$ guards and $p$ raw $X$ gap positions sent to $q$. Either contribution implies the first alternative.

## Counting intervals across cuts

Suppose there were a trajectory as in the theorem, stopped upon reaching zero. The complete word $w=p_h v_{h-1}\cdots v_0 z_0$ avoids $q$. Mark the $h+1$ cuts just before the $z_i$. Between consecutive cuts and at both ends the lengths are at most $Cn$. Empty blocks can give coincident cuts, counted with multiplicity.

We first identify **$p$ separate intervals** in any avoiding word. Parse $w$ from the start into blocks $H(e)$ followed by clocks. Trace the preimage of $q$ on $Qa$ backwards, using the whole set $Qa$ at each boundary. It starts at $\{q\}$ after ignoring the trailing clocks, and finishes empty. At the last backwards loss of all core points, the test just before the update contains $q$ and excludes $G_0$, since $q$ always maps to $G_0$. The block must be active. Thus its inverse test includes the $p$ consecutive $X$ anchors feeding the gap.

Track these $p$ points backwards separately. At each earlier block choose one $X$ anchor supplier of each tracked point when possible. The chosen suppliers are distinct. When no such supplier exists, property 1 gives an entire interval $J_j$ on the physical $Y$ ring at that gate, all feeding the tracked point. Record that gate and interval, and stop tracking this point. Each of the $p$ lines must stop, since the final inverse test is empty. For different points lost at the same gate the intervals are disjoint.

Put $d=\lfloor\sqrt p/8\rfloor$. Take $p$ so large that $d\ge25C+8$. For a recorded gate let $g$ be the number of letters strictly before it. Then $g\ge2dm$. Otherwise start with the full anchor list on $Y$ and run up to the gate. The final rotation puts its designated interval of $p$ anchor indices onto $J_j$. By property 2 at least one point arrives, contradicting avoidance.

Consider a marked cut $i$ at position $l$ in $[g-2dm,g]$. **At least $p/2$ points of $R_i$ feed this particular interval along the intervening word, staying on $Y$ until the gate.** Here the choice of representing prefix matters. Define the phase of a cut as the number of clocks since the last gate modulo $D$, counting from the start if there is no gate. If $R_i$ is proper, its only guard has exactly this phase. To see this, start at the cut following $p_h$ and move forward. For a block $v_i$ containing a gate, $Qp_{i+1}v_i$ still contains the guard with the final phase by core survival for length at most $2Cn$. The inclusion into $R_i$ forces agreement. Pure clocks transport the phase, and pure clocks from a full image force another full image.

If $R_i$ is proper, run $p_i$ and then the intervening letters up to the recorded gate, stopping before the gate letter. Use just the paths starting on the $Y$ anchors and staying on that ring. If $R_i=Q$, start with the entire $Y$ anchor list rotated by the phase at the cut. In both cases the final rotation is the correct one for $J_j$. The number of charged blocks before that rotation is at most $25C+2d+8\le3d$. By property 2 at most $3d(3d+1)\le p/2$ desired outputs are lost. Distinct outputs require distinct points at the cut. All of these points are counted by $k_i$.

Contributions at the same cut from different records are disjoint. For two different gate times, the path for the earlier gate is on $X$ at the later gate and the other path is still on $Y$ immediately before that gate. This follows from tracking each point by $X$ suppliers after its transfer. A single point at the cut cannot follow both paths.

## The contradiction

Each interval of positions $[g-2dm,g]$ has at least $2d/(25C)-1$ marked cuts. We may discard any fixed number $b$ of initial updates, ignoring the cuts with $i<b$. Double counting the contributions just proved gives

$$
 \sum_{i=b}^h k_i \ \ge\
 \frac{p^2}{2}\left(\frac{2d}{25C}-1-b\right).
$$

If $R_0\ne Q$ we can take $b=0$ and $k_0=O_C(p)$ by the short-suffix bound. Otherwise there is an index $b\le\lceil25/c\rceil$ with $k_b<m$. Indeed while the counts remain positive, $1/k_{i+1}-1/k_i\ge c/n$. The suffix $z_b$ has length at most $(b+1)Cn$, so $k_b=O_{C,c}(p)$. From that point on, strict decrease alone gives $\sum_{i=b}^h k_i\le k_b(k_b+1)/2$. This contradicts the displayed inequality as $d$ grows. The argument even permits the quantitative rate to be dropped as soon as the count falls below $m$.

This is a bound on the sum of counts at the cuts. An arbitrary avoiding word need not satisfy the upper bound on that sum. In particular the argument does not refute a different amortized algorithm for the unrestricted problem.

## An unrestricted avoiding word

In fact this family admits words of length $O(np\log p)$. Since $n=1536p^3+1$, the family is consistent with the conjectured upper exponent.

Put $x=s-3p=d_1$. On $Qa$ the suffix $H(B-x)$ has exactly the $p$ predecessors $X_x,\ldots,X_{x+p-1}$ of the target. Prepend $H(3p)H(3m)$ a total of $p$ times. If the current $X$ interval is $[x,x+j)$, where $1\le j\le p$, its inverse under $H(3m)$ on $X$ is $[s,s+j-1)$. The window starts at compressed index $3m$, the first skip occurs at $3m+s$, the next is more than $p$ labels away, and the extra labels at the end extend less than $3p$ into a second turn. The guard goes to $X_0$, outside the test. The uncharged block rotates the reduced interval back to start at $x$. Neither block can introduce a core point from a $Y$ test. Thus only a subset of $Y$ remains after these $p$ rounds.

Given a nonempty $Y$ test of size $t$, prepend $H(3m)$ followed by a rotation of $Y$ implemented by uncharged blocks. Averaging uniformly over all $A$ possible rotations, exactly $A-R$ inputs have a $Y$ output before rotation and each hits the test with probability $t/A$. No other input supplies it. A choice therefore leaves at most $(1-R/A)t$ predecessors, or equivalently removes at least $\lceil Rt/A\rceil$. This last step uses the integer averaging argument in [Su’s construction](https://doi.org/10.5281/zenodo.25666048). Fewer than $2+(A/R)\log A$ rounds suffice. Prepend $a$ to cover every initial state.

## Checks and the formal statement

[Counting.lean](Counting.lean), [Cuts.lean](Cuts.lean) and [Rate.lean](Rate.lean) prove a finite version of the double count using the [original binary action](../../lean/StateAvoidance.lean). In particular `Path.update` validates the predecessor update with changing images. The formalization takes the small-count estimate and the suppliers for the recorded intervals as hypotheses. The construction, connectivity, synchronization, window arguments and verification of these hypotheses for the family are written proofs.

Here is the correspondence for `Path.no_path`. Take $L'$ a positive integer with $L'c\ge1$. The Lean rate inequality is $k_i^2\le L'n(k_i-k_{i+1})$ while $k_i\ge m$. The proof uses a coarser cutoff of $625L'$ initial blocks. After discarding $b$ of them, it allows a word budget $B'=(b+1)\lceil Cn\rceil$. Choose an integer $K$ bounding the ratio of the new initial count to $p$ for all these finitely many values of $b$. Set $d'=2K^2+1$ and $r'=\lceil p/2\rceil$. For sufficiently large $p$ one has $(d'+2)B'\le 2dm$.

In `Path.Records`, time is measured from the right, so the recorded gate at position $g$ has time $|w|-g$. The common terminal suffix starts at the boundary with the $p$ tracked $X$ anchors. Every contributing point goes to the corresponding one of those $p$ distinct anchors at that boundary. This gives `supplier` for the preceding $(d'+1)B'$ letters by the interval argument. The remaining fields express the splitting of the actual word and the distance from its start. The finite theorem would give $p d' r'\le (Kp)^2$, a contradiction.

Run `sh replay.sh` here with Lean 4.19.0 and Python 3.10 or later. Set `LEAN_BIN` to the executable path if needed. The script checks the [axiom reports](axioms.txt) and reproduces the [certificates](certificates.json). The [checker](check.py) constructs both rows, scans every phase on both rings, verifies the connectivity paths, checks explicit reset operations and replays the unrestricted avoiding word. For $p=8$ this word has 4,904,118 letters on 786,433 states. The count on the gate image at the successive stages of removing the first ring is $8,15,22,29,36,42,48,54,60$. The finite examples illustrate the growth of the count. The impossibility theorem uses sufficiently large $p$ depending on the proposed constants.
