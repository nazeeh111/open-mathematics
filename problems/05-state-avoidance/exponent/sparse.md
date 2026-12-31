# Avoidance when few positions miss an input from their own cycle

Let a permutation letter $a$ have cycles $C_0,\ldots,C_d$, with $q\in C_0$, $d\ge1$. For the other letter $b$ put $s_j=|C_j\setminus C_j b|$ and $S=\sum_{j=1}^d s_j$. Thus $s_j$ counts positions of cycle $j$ receiving no input on that same cycle under $b$.

**Theorem.** In every complete, strongly connected, synchronizing binary automaton of this form, with $E=1+dS$,

$$
\operatorname{av}(q)\le 2n\left(1+2Ed\log(3n^6)\right).
$$

Here $\operatorname{av}(q)$ is the shortest length of a word sending no state to $q$. In particular the exponent is at most $3/2+o(1)$ if $d^2 S\le n^{1/2+o(1)}$. For bounded $s_j$ this permits $d$ of order $n^{1/6}$. The condition can fail even for $d=2$.

## What pays for progress

Consider a random word $V$ of length at most $L$ taking a set $R$ into itself, with $q\in R$. Give each member a positive integer weight, writing $K=w(q)$. Preimages below are restricted to $R$. Suppose

* the mean mass of $V^{-1}T$ equals $w(T)$ for each $T\subseteq R$,
* the mass of $V^{-1}\{q\}$ is nonconstant and $qV$ reaches every point of $R$ with positive probability,
* for every $y\in R$ with $w(y)<K$,

$$
\Pr\left(w(V^{-1}\{y\})<w(y)\right)\le E\Pr(qV=y).
$$

Start with a word of predecessor mass below $K$, which exists by the first two conditions. At any subsequent nonempty predecessor set $T$ of mass $W<K$, let $J$ be the minimum mass over all prepended blocks. A decrease requires a deficit at some $y\in T$. Its probability $p_-$ is at most $E p_q$ by a union bound, where $p_q=\Pr(qV\in T)>0$. The hit event forces the new mass to be at least $K$. Mean preservation now gives

$$
p_-(W-J)\ge p_q(K-W),\qquad
E(K-J)\ge (E+1)(K-W).
$$

Prepend a minimizing block. The initial gap below $K$ is at least one and can never exceed $K$. It multiplies by at least $1+1/E$ at each positive step, so at most $2E\log K$ further steps suffice when $E\ge1$. If a projection to $R$ is needed, prepend it last. The finite argument, including the implication from pointwise frequencies to all eligible suffixes, is proved in [Sparse.lean](lean/Sparse.lean).

## Constructing the law

The construction allows arbitrary tails and more letters. Take $p=a^n$, or the empty word if $a$ is a permutation, and $R=Qp$. If $q\notin R$ we are done. Otherwise number its cycle zero. For each $i>0$ choose a path $u_i$ of length at most $n$ from $q$ to cycle $i$ and a positive integer $M_i$ with $\sum_i M_i\le n$. Set

$$
e_{ij}=|C_j\setminus C_j u_i p|,\qquad
E=1+\left\lceil\max_{1\le j\le d}\frac{\sum_{i=1}^d M_i e_{ij}}{M_j}\right\rceil.
$$

Choose any one representative on each cycle. Take one shortest path between representatives of each ordered pair of cycles. Add words for a basis of the columns $(M_u f,1)$, $|u|\le n$, where $M_u$ is the transition matrix and $f$ indicates the preimage of $q$ under $p$. The multiset has size $N_0\le(d+1)^2+n+1$. Add $nN_0 M_i$ copies of each $u_i$, obtaining $N\le 3n^4$ words. Draw $u$ uniformly with multiplicity and take $V=upa^J$, where $J$ is the sum of independent uniform offsets, one from each cycle. This is uniform modulo each cycle length separately. Thus $L\le3n$, or $L\le2n$ for a permutation.

Apply the [stationary-row argument](README.md). Representative paths give a positive transition matrix on cycles. Its $d$ independent integer equations have coefficients of absolute value at most $Nn$. Signed maximal minors give positive integer weights, constant on each cycle and bounded by $d!(Nn)^d\le(3n^6)^d$. The basis and the positive probability of phase zero give nonconstancy by the short-discrepancy proof. The paths $u_i$ reach every other cycle from $q$. An empty word is present as the shortest path from a representative to itself. With the final rotation these choices give positive probability of reaching every state from $q$.

Fix $y\in C_j$ with $j>0$. One predecessor on its own cycle supplies its entire former mass. Among copies of $u_i$ the chance of missing such a predecessor is exactly $e_{ij}/|C_j|$. The original $N_0$ paths contribute at most $N_0/N$ to the deficit probability. The copies of $u_j$ alone give $\Pr(qV=y)\ge nN_0M_j/(N|C_j|)$. Dividing gives the required frequency inequality since $|C_j|/(nM_j)\le1$. Points of $C_0$ have mass $K$ and need no estimate.

In the binary permutation case each $s_j$ is positive, or $C_j$ would be closed under both letters. On the directed graph of cycles, join $i$ to $j$ whenever $b$ sends some input of $C_i$ to $C_j$. Strong connectivity supplies a simple path from cycle zero to each cycle. Rotate within each visited cycle to the appropriate departure point before reading $b$. Such a word uses at most $d$ copies of $b$. Its length is at most $n$, since each departure costs at most the size of a different cycle. A rotation preserves the number of points missing in $C_j$ from the current image of $C_j$. Applying $b$ increases that number by at most $s_j$, since removing one input removes at most one output. Hence $e_{ij}\le d s_j$. Taking $M_j=s_j$ gives $E\le 1+d S$, proving the theorem.

## Checks

Run `python3 -IB sparse.py | diff -u sparse.json -`. The program uses exact integer multiplicities and checks the frequency inequality on all 289 low-mass nonempty subsets of 90 seeded instances, 17 of which include tails. It also checks two more small tables, a 22-state example and four examples with increasing numbers of cycles. On the seven-state example the mass drops from 12,751 to 12,732 as the predecessor count rises from one to two. In the family of $c$ cycles of length $m$, the word $b^c$ sends all of column zero to position one on the first cycle and leaves the other columns alone. Thus $(b^c a^{m-1})^m$ resets to position zero on the first cycle.

Run `sh lean/replay.sh` here with Lean 4.19.0 to check the [formal result](lean/Sparse.lean) and its axiom report. For the spread assumption in Lean take $D$ to be the size of the list of blocks with multiplicities. Each cyclic state receives at least one hit from $q$, so a set of $t$ cyclic states receives at least $t$ hits. The finite theorem takes the sampling law, its pointwise bound and a power inequality for the step budget as inputs. Its dependencies are `propext`, `Classical.choice` and `Quot.sound`. The construction of the law, the bound on the missing counts and the asymptotic comparison have the written proofs above. The estimate leaves the unrestricted exponent unresolved.
