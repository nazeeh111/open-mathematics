# Comparing reversals by the symmetries left after deleting their endpoints

**Partial result.** Fix an arc $u\to v$. Symmetries of the tournament left by deleting its endpoints give a sufficient test for a reversal that decreases triangles and weakly decreases the number of cycles at every length. The test can succeed when every arc of the original tournament has a shortcut. For an arc-transitive remainder it reduces to a comparison between the outdegree gap and one signed edge sum. The resulting test detects a strict decrease at *every* length in a fraction $1/2-O(r^{-1/2})$ of the uniformly random attachments of two vertices to any such remainder of order $r$.

## A test for an arbitrary remainder

Write $R=T-\{u,v\}$, let $p_x,q_x$ indicate that $u,v$ respectively beat $x$, and set
$$F(x,y)=p_x(1-q_y)-q_x(1-p_y).$$
Let $K_h(x,y)$ count simple $h$-edge paths in $R$ from $x$ to $y$, with $K_0=I$. Every gained or lost simple cycle has a unique starting point just after the flipped edge. Consequently the signed change at length $h+3$ is $\sum_{x,y}K_h(x,y)F(x,y)$. This is the [ordered-interior formula](endpoint-weights.md).

An automorphism $f$ of $R$ acts on ordered pairs coordinatewise. An isomorphism $f$ from $R$ to its converse acts by $(x,y)\mapsto(f(y),f(x))$. These maps generate a group preserving every $K_h$, since reversing the vertex order of a path compensates for reversal of all arcs. If the sum of $F$ over each ordered-pair orbit is nonpositive, then the change is nonpositive at every length. If also $\sum_x F(x,x)<0$, triangle descent makes the total strict. This condition allows positive entries of $F$ within an orbit.

In the [eight-vertex boundary fixtures](switch-round.md), the test finds three arcs in the tournament with 424 cycles. Each reversal changes the counts at lengths three through eight by $(-1,-3,-7,-13,-15,-9)$. All arcs in this example have shortcuts. In the 397-cycle fixture the test finds no edge, although direct counts give 21 decreasing reversals.

## An arbitrary two-vertex extension of an arc-transitive core

Suppose $R$ has order $r\ge3$ and its automorphism group is transitive on vertices and on arcs. Let $A$ be its adjacency matrix, $S=A-A^t$, $d=\sum_x(q_x-p_x)$, and $H=p^tSq$. At each $h$ one has $K_h=aI+bA+cA^t$, with nonnegative integer coefficients depending on $h$. Indeed there are just three orbits under the automorphisms, comprising the diagonal, arcs, and reversed arcs. The respective sums of $F$ are
$$-d,\qquad -(r-1)d/2-H,\qquad -(r-1)d/2+H.$$
To see this, the first sum is immediate. The sum over all pairs is $-rd$, and the difference of the last two sums is $-2p^tSq$, using the zero row and column sums of $S$. This also gives the **exact** reversal change at each length by weighting the three displayed sums by $a,b,c$.

Thus $(r-1)d>2|H|$ guarantees strict descent at every length from three to $r+2$. Every $K_h$ in this range has a positive entry, since a tournament has a Hamilton path and its prefixes have all the required lengths. A Hamilton path can be built by inserting each new vertex before the first vertex it beats, or appending it when there is none. The strict threshold is sharp for this test. Take $p$ to indicate the out-neighbors of a vertex $w$ and add $w$ to that set for $q$. Then $d=1$ and $H=-(r-1)/2$, since each member of the set loses to $w$ and $p^tSp=0$. At length four the kernel is $A$, so the change is zero. Positive $d$ alone does not suffice for this lengthwise assertion. An explicit order-seven Paley core with $d=1$ and $H=-4$ gives one fewer triangle and one more four-cycle after reversal. Its total decreases.

## How often the test succeeds

Keep the core and $u\to v$ fixed. Assign each bit of $p,q$ independently and uniformly. Let $t=|p|$ and $k=|q|$ denote the numbers of ones. Conditional on $p,k$, the vector $q$ selects a uniform $k$-subset of the $r$ coordinates of $S^tp$, whose sum is zero. We have
$$SS^t=rI-J.$$
In fact the symmetric matrix on the left has constant diagonal $r-1$. Arc transitivity and symmetry make its off-diagonal entries constant, and its row sums vanish, so those entries are $-1$. It follows that $\|S^tp\|^2=t(r-t)$. Expanding the second moment of a uniform subset sum, with each distinct pair included with probability $k(k-1)/(r(r-1))$, gives
$$\mathbb E(H^2\mid p,k)=\frac{k(r-k)t(r-t)}{r(r-1)}\le\frac{r^3}{16(r-1)}.$$
For each positive $d=k-t$, the conditional chance that the test fails is therefore at most $r^3/(4(r-1)^3d^2)$. The same bound holds conditional on $d$ alone. The variable $d+r$ is binomial with parameters $2r,1/2$, so its largest atom is $M=4^{-r}\binom{2r}{r}=O(r^{-1/2})$. By symmetry $\Pr(d>0)=(1-M)/2$. Summing the failure bound over positive $d$ now costs at most $M r^3\pi^2/(24(r-1)^3)$. The success probability is between this quantity subtracted from $(1-M)/2$ and $(1-M)/2$. Since strict descent at every length requires $d>0$ already at length three, the actual probability of simultaneous strict descent obeys the same bounds. Stirling’s formula also gives $M$ of order $r^{-1/2}$, so the deficit from one half has precisely that order, uniformly over the core. Interchanging $p$ and $q$ negates every change. Thus all but an $O(r^{-1/2})$ fraction of attachments give the **same strict sign at every length**, with either sign equally frequent.

## Replay and remaining gap

Run `python3 endpoint-orbits.py`. The [checker](endpoint-orbits.py) enumerates residual symmetries on both boundary fixtures and independently recounts the certified reversals. For the Paley cores on three and seven vertices it computes the simple path kernels and evaluates every pair of attachment masks. For order seven the test certifies 6,042 of 16,384 attachments, and the exact kernels give 6,238 strict descents at every length. [Transcript](endpoint-orbits.txt)

[EndpointOrbits.lean](lean/EndpointOrbits.lean) checks the weighted orbit-sum implication for arbitrary finite lists of endpoint pairs. The correspondence with graph paths, the group actions and the probability estimates are prose proofs. A separate Codex reviewer checked the sign formulas, the frequency estimate and the equality example.

The test is sufficient. A tournament with trivial residual symmetries can force the orbit comparisons to be checked entry by entry. The 397-cycle fixture demonstrates that even testing every edge can leave the total descent unexplained. The full tournament question remains open. [Open Problem Garden](https://www.openproblemgarden.org/op/adams_conjecture) · [Thomassen's disproof for oriented graphs](https://doi.org/10.1016/j.jctb.2023.01.005)
