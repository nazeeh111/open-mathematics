# Three-register periodic gates

Consider a binary complete DFA on one distinguished state $q$ and three registers of lengths $P,X,Y\ge1$. The clock letter $b$ fixes $q$ and rotates each register. The gate letter $a$ sends $q$ to the first register's anchor $p$ and sends every other state to one of $q,p,x,y$, where $x,y$ are the other two anchors. The output row of each register is arbitrary.

**Theorem.** If the automaton is strongly connected and synchronizing, it has a word of length at most $2(P+X+Y)-1=2n-3$ avoiding $q$.

The proof only needs finite avoidance and a gate image containing all four anchors. The theorem is specific to this target and transition structure. The known seven-state equality example lies outside this class because its clock has one register and its gate has several outputs inside that register.

## Reduction to four surviving images

Write $m=P+X+Y$. A first useful letter from $Q$ must be $a$, since $b$ permutes $Q$. Strong connectivity forces the image under $a$ to be $F=\{q,p,x,y\}$. In fact $b$ alone cannot enter another register or enter $q$, so a path from outside each register to its anchor must use an $a$ edge with that anchor as an output. Also $a(q)=p$.

After that first gate, write the remaining word as blocks $b^t a$ of cost $t+1$. A trailing block of clock letters can be deleted because it does not affect the presence of $q$. Every block whose output still contains $q$ also contains $p$, which comes from the input state $q$. There are only four live images
\[
S=\{q,p\},\qquad T_x=\{q,p,x\},\qquad T_y=\{q,p,y\},\qquad F=\{q,p,x,y\}.
\]
Write $u,v,w,f$ for their shortest avoidance lengths, where we label $x,y$ so that $v\ge w$. These lengths are finite because synchronization and strong connectivity supply a reset to a state different from $q$. The length from $Q$ is exactly $1+f$.

Let $p_t,x_t,y_t$ be the outputs of $a$ from the respective anchors after $t$ clocks. They are periodic with periods $P,X,Y$. The pair $S$ stays unchanged under a block precisely when $p_t=q$. Otherwise it avoids $q$. Thus $u$ is the first cost for which $p_t\ne q$, and $u\le P$.

## Period facts

If two periodic sequences with periods $h,k$ agree on the first $h+k-g$ terms, where $g=\gcd(h,k)$, they agree everywhere and their common sequence has period $g$. For completeness, a word of that length with periods $h<k$ has a prefix of length $k-g$ with periods $h$ and $k-h$. Indeed two positions in that prefix separated by $k-h$ are identified by taking a $k$-step and then reversing an $h$-step within the original word. Induction on $h+k$ gives period $g$ on the prefix. Since $k-g\ge h$, the period $h$ extends the $g$-periodic prefix to the entire word. The equal-period case is immediate. Since the common initial word includes a full period of each infinite sequence, both sequences are determined by it.

A second fact bounds the first block that changes $F$. For each $z\in\{q,x,y\}$ define
\[
H_z(t)=\mathbf 1_{p_t=z}+\mathbf 1_{x_t=z}+\mathbf 1_{y_t=z}-1.
\]
With $E$ the forward shift on sequences, the monic polynomial
\[
R(E)=\frac{(E^P-1)(E^X-1)(E^Y-1)}{(E-1)^2}
\]
annihilates each $H_z$. The quotient is a polynomial divisible by each of the three period polynomials and by $E-1$, which annihilates constants. Its degree is $m-2$. If $F$ mapped to $F$ for the first $m-2$ phases, the outputs $p_t,x_t,y_t$ would be a permutation of $q,x,y$ throughout those phases, so each $H_z$ would vanish there. Its monic recurrence would force it to vanish at every phase. Then every block would preserve $F$, contradicting finite avoidance. Therefore some block changes $F$ at cost at most $m-2$.

Call a triple directly reducible if some block avoids $q$ or reduces its image size. If the two row outputs for $T_x$ fail to reduce it, they consist of exactly one $q$ and one of $x,y$. In particular neither row outputs $p$. During a stretch of $P+X-\gcd(P,X)$ such phases, the two $q$-indicators are complementary throughout the stretch, hence complementary forever by the first period fact. That stretch also samples all phases of each row, so neither row can ever output $p$. Thus if $T_x$ is directly reducible, a reducing block has cost at most $P+X-\gcd(P,X)$. The same statement holds for $T_y$ with $Y$ in place of $X$.

## Proof of the bound

Suppose $f\ge2m-1$. The block changing $F$ at cost at most $m-2$ cannot avoid $q$ directly under this hypothesis. It reaches a smaller live image of distance at least $m+1$. Since $u\le P$ and $v\ge w$, this forces $v\ge m+1$. Set $L=f-v-1$. All blocks with cost at most $L$ preserve $F$, since changing it would leave distance at most $v$ and yield an avoiding word shorter than $f$.

**Case 1. $T_x$ is directly reducible.** Put $g=\gcd(P,X)$. A reducing block either avoids $q$ or leaves the live pair, so
\[
v\le P+X-g+u.
\]
It follows from $v\ge m+1$ that $u\ge Y+g+1$. Also
\[
L\ge 2m-1-(P+X-g+u)-1\ge X+2Y+g-2\ge Y.
\]
For the first $Y$ phases, $p_t=q$ because $u>Y$, and $F$ remains full. Thus $y_t$ is in $\{x,y\}$ in every phase of its period. It follows that $w\le u$, because the first block with $p_t\ne q$ avoids from $T_y$.

During the same first $Y$ phases, $T_x$ cannot map to $T_y$. Otherwise $v\le Y+w\le Y+P<m+1$. The full-permutation condition together with $p_t=q$ therefore forces $x_t=x$ and $y_t=y$ in those phases. Consequently the $y$ row outputs $y$ at all phases. Apply a reducing block for $T_x$ to $F$. The extra output $y$ cannot restore $q$ if the block avoids, and if it yields the pair $S$ from $T_x$ then it yields $T_y$ from $F$. This gives
\[
f\le P+X-g+w\le 2P+X-g<2m-1,
\]
a contradiction.

**Case 2. $T_x$ is not directly reducible.** The $q$-indicators of the $p$ and $x$ rows are complementary forever and have common period $g=\gcd(P,X)$. Neither row ever outputs $p$. In particular $u\le g$. A block must eventually switch $T_x$ to $T_y$, since remaining at $T_x$ forever would preclude avoidance. Such a block occurs exactly when one of the $p,x$ rows outputs $y$, so the first has cost at most $\max(P,X)$. The other triple $T_y$ must be directly reducible, since if both triples could only remain triples, avoidance from either would be impossible.

Here the first period fact applies to the $q$-indicators with periods $g$ and $Y$. If $T_y$ were to fail to reduce for its first $g+Y-\gcd(g,Y)$ phases, its indicator would remain complementary to the $p$ indicator forever and its row would never output $p$. The $p$ row already never outputs $p$, so $T_y$ would never reduce, a contradiction. Hence
\[
w\le g+Y-\gcd(g,Y)+u,
\qquad
v\le\max(P,X)+2g+Y-1.
\]
Therefore
\[
L\ge\max(P,X)+2\min(P,X)+Y-2g-1\ge Y.
\]
The first $Y$ phases preserve $F$. In particular the $y$ row does not output $q$ anywhere in these phases if the $p,x$ rows already output exactly one $q$. Thus the $y$ row never outputs $q$, and the first phase with $p_t\ne q$ yields $w\le u$. Switching from $T_x$ to $T_y$ then gives $v\le\max(P,X)+u\le P+X$, a contradiction.

Both cases exclude $f\ge2m-1$, proving the theorem.

## Exact synthesis

The [SMT-LIB generator](synthesize.py) predates the proof and can test both stricter and relaxed thresholds. It uses two bits for each periodic row entry. The four live images have bounded unsigned potentials. At each block of cost less than the bound, an avoiding move requires source potential at most the cost, while a live move requires source potential at most the cost plus destination potential. For each image the clipped true distance is a valid potential. Conversely each lower-bound claim telescopes along an avoiding path. No overflow is possible because the bit width represents twice the clipping bound.

Strong connectivity is equivalent to connectivity of the directed anchor graph, where every output of a row is an edge from that anchor. Each proper nonempty cut must have an outgoing edge. Synchronization is equivalent to mergeability of every anchor pair, since applying $a$ once sends all states to anchors. A pair's successor depends only on the phase modulo the least common multiple of its two periods. Positive ranks at most six in the unordered pair graph give certificates that every pair can merge. A block succeeding to a distinct pair must decrease its certificate rank. Conversely shortest merge lengths in blocks give such ranks whenever merging is possible.

Run `PYTHONDONTWRITEBYTECODE=1 python3 replay.py --z3 /absolute/path/to/z3 | diff - results.txt` from this directory. The [replay results](results.txt) record validation with Z3 4.15.5. The SAT controls are independently checked on the original binary DFA. The proof above establishes the unrestricted-period theorem independently of the solver.
