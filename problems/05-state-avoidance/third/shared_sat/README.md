# Three gate anchors on one cycle

The state set is a clock cycle $\mathbb Z_m$ and a fixed state $q$. The letter $b$ adds one on the cycle and fixes $q$. There are three distinct gate anchors $p=0$, $x$, $y$ in the cycle, with $0<x<y<m$. The letter $a$ maps $q$ to $p$ and has one cyclic output row
\[
r\colon\mathbb Z_m\longrightarrow\{q,p,x,y\}.
\]
The row contains $q,x,y$, so the gate has rank four and the DFA is strongly connected. A row need not contain $p$ because $a(q)=p$. Synchronization is required for the synthesis. The target is $q$.

The computations optimize over **all** row words and all anchor offsets at each stated period. The rank-four case is essential for this search. The general conjecture already holds with a letter of rank at most three.

## Exact macro criterion

The first useful letter is $a$, since an initial power of $b$ permutes the full state set. Its image is $F=\{q,p,x,y\}$. Afterward, use blocks $b^t a$ costing $t+1$. Any image containing $q$ after such a block contains $p$ as well, so the only live images are
\[
S=\{q,p\},\quad T_x=\{q,p,x\},\quad T_y=\{q,p,y\},\quad F.
\]
Powers of $b$ at the end of an avoiding word do not affect whether $q$ is absent. The $a$ outputs from $p,x,y$ after $t$ clocks are respectively $r_t,r_{t+x},r_{t+y}$, with subscripts taken modulo $m$. It suffices to use $0\le t<m$, since a larger phase gives the same block action at a greater cost. Thus the avoidance length from all states is one plus the shortest weighted path from $F$ to omission in this four-vertex graph.

The [SMT-LIB generator](synthesize.py) uses a two-bit variable for each entry of $r$. It constrains $0<x<y<m$ and uses modular wire rotations controlled by each bit of the offsets to access both translates of $r$. For a requested lower bound $D$ on avoidance from the full state set, assign each live image a potential between $0$ and $D-1$, with the potential for $F$ fixed at $D-1$. Every edge bounds the source potential above by its block cost plus the destination potential, with omission assigned zero. Costs at least $D-1$ impose no restriction. True distances clipped at $D-1$ satisfy these constraints whenever the lower bound is true. Conversely the inequalities telescope along any avoiding path. The bit width safely represents all encoded sums.

The gate image consists of anchors. Synchronization holds exactly when every unordered pair of distinct anchors is mergeable. Each pair has some block that merges it or decreases its positive certificate rank in the six-vertex pair graph. The rank can be at most six, since a shortest pair-merging path visits no pair twice.

The [sweep](sweep.py) checks every satisfiable model by reconstructing the original binary DFA. It verifies connectivity and computes both shortest avoidance and reset lengths by full forward subset breadth-first search. For exact optimization it also requires the next higher threshold to be unsatisfiable.

## Finite outcomes

[Exact maxima](maxima.txt) for periods 4 through 13 are respectively
\[
8,9,12,13,14,15,18,19,20,21.
\]
There is no synchronizing rank-four example at period three. Equality $d(q)=2m$ occurs at periods four and six in this range. The witnesses include \((m,x,y,r)=(4,2,3,0032)\) and the known seven-state witness \((6,3,4,000232)\). The digits $0,1,2,3$ encode $q,p,x,y$.

The [threshold sweep](thresholds.txt) tests the first possible counterexample length $2m+1$. An UNSAT entry excludes all rank-four rows and all offsets at that size. A timeout is inconclusive. Neither finite search implies the bound for unrestricted periods.

## A family with exact distance near three halves of the cycle length

Choose odd $k\ge3$ and $\epsilon\in\{0,1\}$. Put $m=2k+\epsilon$, $x=k$, $y=k+1$, and
```text
row = k copies of 0, then k alternating symbols 2,3,2,3,…,2, then ε copies of 0.
```
This family has exact avoidance distance $3k+3+\epsilon$. The following table records the cheapest blocks connecting distinct live images or reaching omission. A dash means no such block. The direct drop from $T_x$ to $S$ occurs only when $\epsilon=1$, and the direct omission from $T_y$ occurs only when $\epsilon=0$.

| Source | $F$ | $T_x$ | $T_y$ | $S$ | Omission |
| --- | --- | --- | --- | --- | --- |
| $F$ | — | $k$ | $k+2$ | — | — |
| $T_x$ | — | — | $2$ | $2k+1$ if odd period | — |
| $T_y$ | — | $2$ | — | $k$ | $2k$ if even period |
| $S$ | — | — | — | — | $k+1$ |

For $0\le t<k-1$, the three outer outputs are $0$ and the two distinct symbols of an adjacent alternating pair. Hence $F$ stays full. At $t=k-1$, the three outputs are $0,2,0$, giving the first block to $T_x$. At $t=k+1$, they are $3,0,0$, giving the first block to $T_y$. There is no phase where all three are zero or all three are nonzero. On $T_x$, the $p$ and $x$ rows are zero on complementary halves, except for the phase $t=2k$ in the odd period when both are zero. The $T_x$ block at $t=1$ switches to $T_y$. On $T_y$, the simultaneous zeros first occur at $t=k-1$ and the first switch to $T_x$ occurs at $t=1$. Both rows are nonzero simultaneously only at $t=2k-1$ in the even period. The pair first omits $q$ at $t=k$. These phases give the table after adding one to each block exponent.

The table gives distances $k+1,,2k+2+\epsilon,,2k+\epsilon$ from $S,T_x,T_y$ respectively. From $F$ one pays $3k+2+\epsilon$, and the initial gate contributes one. A shortest word reaches the avoiding image $\{p,x\}$. Applying $a$, then $ba$, then $b^{k-1}a$ takes this pair through $\{q,x\}$ and $\{p,y\}$ to $\{q\}$, proving synchronization.

## An unconditional criterion for direct triple avoidance

Suppose both $T_x$ and $T_y$ admit a directly avoiding block. Then this family satisfies $d(q)\le2m$. In particular the condition holds whenever $2|a^{-1}(q)|<m$, since a pair of translates of $a^{-1}(q)$ cannot cover the cycle.

Let $j$ be the cost of the first block that changes $F$. Such a block exists because $F$ is avoidable, and $j\le m$. The distance from either triple is at most $m$. The pair's distance is the first phase when $r_t\ne q$, plus one. This is at most $m-1$, since both colors $x,y$ occur in the row. Thus $j\le m-1$ gives an avoiding continuation from $F$ of cost at most $2m-1$ in all cases.

If $j=m$, each of the first $m-1$ phases must output a permutation of $q,x,y$ from the three outer anchors. The three shifted windows cover the cycle, so no outer row symbol $p$ occurs anywhere. Each of the three colors appears a multiple of three times among the triple outputs over all $m$ phases, since every row entry is read three times. Consequently the three color counts in the last phase are congruent to one another modulo three. The only feasible count vectors are $(1,1,1)$ and permutations of $(3,0,0)$. The first contradicts the choice of $j$; the second either omits $q$ or goes to $S$. The one remaining pair step costs at most $m-1$, so the total from $F$ is again at most $2m-1$.

## A bound for dense target fibers

Let $h=m-|a^{-1}(q)|$ be the number of nonzero row entries and assume $2h<m$. Each triple has a reducing block of cost at most $2h+1$. In the first $2h+1$ phases two outer rows with at most $2h$ nonzero occurrences must have a simultaneous zero. Similarly $F$ changes within block cost $\lfloor 3h/2\rfloor+1$, since each phase preserving it uses two of the three rows' $3h$ nonzero occurrences. If $u$ is the pair distance, adding the initial gate gives $d(q)\le\lfloor7h/2\rfloor+u+3$.

When $u\le h+1$, this gives $d(q)\le\lfloor9h/2\rfloor+4$. If $u>h+1$, the first $h+1$ entries of the $p$ row are zero, and every other outer row has a zero somewhere in this interval. Each triple then reduces within $h+1$ and $F$ also changes within $h+1$. Using $u\le m-h+1$ gives $d(q)\le m+h+4$ in this second case. Thus the conjectured bound holds whenever $2h<m$, $\lfloor9h/2\rfloor+4\le 2m$, and $h+4\le m$.

## Replay

Run from this directory with Z3 4.15.5. The exact-maxima optimization can return different maximizing rows, which are individually checked.
```sh
PYTHONDONTWRITEBYTECODE=1 python3 sweep.py 3 4 5 6 7 8 9 10 11 12 13 --maximize --timeout 45 --z3 /path/to/z3
PYTHONDONTWRITEBYTECODE=1 python3 sweep.py $(seq 3 32) --timeout 60 --z3 /path/to/z3
```
