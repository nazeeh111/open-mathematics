# Single-state avoidance in binary automata

A complete binary automaton has two total maps on $n\ge2$ states. Write $xw$ for the result of reading a word from state $x$, from left to right. Assume that every state can reach every other state, and that some word sends them all to the same state. Let $\operatorname{av}(q)$ be the shortest length of a word that sends **no** state to the specified target $q$.

Let $A_2(n)$ be the maximum of this length over all such machines and targets. **Whether $A_2(n)=n^{3/2+o(1)}$ remains open.** For every $n\ge257$,

$$
\max\left\{\frac{n^{3/2}}{1024},\,\frac{n^{3/2}}{64}-n\right\}
\le A_2(n)\le\frac{n(n+1)}{2}-2.
$$

[Lower bound](ramp/paper.pdf) · [Upper bound with two cycles](#proof-for-two-cycles) · [Remaining obstacle](#what-would-change-the-answer) · [Checks](#reproducible-checks)

## Bounds

**Lower bound for every large order.** The [interval construction](ramp/) gives a binary table for each $n\ge257$ in which $|\operatorname{av}(q)-n^{3/2}/64|\le n$. In particular $\liminf A_2(n)/n^{3/2}\ge1/64$. The [paper](ramp/paper.pdf) and [all-word proof](ramp/Lower.lean) cover arbitrary clock runs.

**Two cycles.** If one letter has exactly two directed cycles, then for every $q$ and every positive integer $s$ with $s^2\ge n$,

$$
\operatorname{av}(q)\le (7+18s)n .
$$

Fixed points count as cycles. Both cycles may have arbitrary trees leading into them. Taking $s=\lceil\sqrt n\rceil$ gives $O(n^{3/2})$. The [Lean theorem](lean/Cycles.lean) uses the [original automaton definitions](../lean/StateAvoidance.lean).

**More cycles.** If one letter has a fixed number $c\ge3$ of cycles, the bound below is $O_c(n^{2-1/c}(\log n)^{1-1/c})$. Both the exponent and the constant depend on $c$. The unrestricted binary exponent remains open in this work.

Two additional estimates allow the number of cycles to grow. Number the cycles $0,\ldots,d$, with $q$ on cycle zero. A target on a tail is avoided within $n$ copies of the chosen letter.

* [Two large cycles](interleaved.md) gives $O(n(\sqrt n+kd\log n))$ if $k$ cyclic states lie outside the target cycle and one largest remaining cycle.
* [Few missing positions](sparse.md) gives $O(n(1+(1+dS)d\log n))$ for a permutation letter. Here $S$ counts positions outside cycle zero that receive no input from their own cycle under the other letter.

A separate [alphabet reduction](selector.md) transfers lower bounds from tables with few nontrivial transitions to binary automata. It accounts for malformed commands and preserves the two structural hypotheses.

The restricted upper bounds use the averaging idea in [Xinping Su's binary construction](https://doi.org/10.5281/zenodo.25666048). The proof below charges for predecessors that return from the target's part of the image. See also the [one-cycle proof](../resume/cycles/).

## Limits of counting arguments

**Choice of suffix.** On [two linked interval machines](relay/), one prescribed suffix forces a block of length $\Omega(n^{3/2})$ in every sequence of returning blocks that strictly reduces the predecessor count to zero. Another suffix gives a decrease of one per linear block on the same image. See the [Lean statement](relay/Sizes.lean) and the [written extension to changing images](relay/#short-prefixes-and-changing-images).

**Adaptive choices.** The [three-ring construction](cascade/) rules out a linear budget for each of the initial words and each returning block with decrement $\lceil c k^2/n\rceil$, for every fixed $c>0$. Even changing the images under the return condition cannot guarantee that rate. The [proof](cascade/#counting-intervals-across-cuts) tracks the surviving intervals at successive cuts. On this family allowing the counts to increase gives an [unrestricted upper bound](cascade/#an-unrestricted-avoiding-word) of $O(n^{4/3}\log n)$.

**Counting visits.** A [different test](returns/) asks whether the required visits to $q$ along a word need more starting states than remain after a chosen prefix. Even after optimizing both words, this test can cost $\Theta(n^2/\log n)$ when avoidance costs $\Theta(n^{3/2})$. Extra states keep the image large but never need to move in the underlying avoiding word. The test does not encompass Su's use of separate continuation words.

## What would change the answer

**For an upper bound, the difficulty is the last group of predecessors.** For every avoidable target and integer $r\ge1$ one can find $r+1$ prefixes of a common word of length at most $(2r-1)n$ whose sets of predecessors are pairwise disjoint. With $r=\lceil\sqrt n\rceil$, one prefix leaves at most $\sqrt n$ predecessors in all of $Q$. [Lemma 2](returns/returns.pdf) and [the Lean proof](returns/Returns.lean) give this first reduction. If $T$ is the set left by such a suffix $z$, a prefix $u$ finishes the job exactly when $Qu\cap T=\varnothing$. Reapplying the count on $T$ alone gives no control over inputs from outside $T$.

Su's recurrence $b'\le b-\lceil eb/m\rceil$ uses a read that removes at least $e$ of $m$ anchors and a rotation that samples the rest uniformly. With several cycles the surviving densities can differ. The [weighted argument](#proof-for-more-cycles) allows increases in the count, but its bound pays for the number of possible small count vectors. Even two outside cycles allow order $r^2$ vectors below size $r$. The two rings of the lower construction also need care. Its clock fixes every chain point, each a separate cycle. The more general [projection proof](#proof-for-two-cycles) applies to that table by using the gate image.

An upper bound could follow from a way to control new arrivals across arbitrarily many cycles in $n^{3/2+o(1)}$ letters. It would suffice to do this for **one well-chosen suffix** on each table and target. On the lower side, a construction would have to force a delay of $\Omega(n^{3/2+\delta})$ against **every** word for some fixed $\delta>0$. The intervals created by the three-ring construction can disappear in parallel. Adding their individual clearing times would overcount. A mechanism forcing those costs to occur in sequence, with no cheaper suffix or prefix, would change the situation.

## Prior results and scope

The [original counterexample](../resolution/) and [all-orders construction](../minimum/) both concern single-state avoidance from the full starting set. [Su’s repository as of 1 January 2027](https://github.com/piggy20060821/automata-rank-and-compression/tree/6ee16da100cfad93efbd42374c194acd3884a297) also treats prescribed-state merging and rank reduction. Either can leave the target present.

- [Su's binary lower bound](https://github.com/piggy20060821/automata-rank-and-compression/blob/6ee16da100cfad93efbd42374c194acd3884a297/binary-state-avoidance/paper/main.tex) is $\Omega(n^{3/2}/\sqrt{\log n})$. The history argument chooses one table that works for all short words. Its $O(n^{3/2})$ upper estimate uses the rotations of that construction.
- [Su's general bound](https://hexagonmath.org/pdf/2612.02734v2) applies to an avoidable state in any complete automaton for $n\ge3$. In the class here, a reset followed by a path to another state guarantees avoidability. This supplies the upper endpoint above.
- The two source proofs were checked on paper and their [lower](https://github.com/piggy20060821/automata-rank-and-compression/blob/6ee16da100cfad93efbd42374c194acd3884a297/binary-state-avoidance/verification/audit.py) and [upper](https://github.com/piggy20060821/automata-rank-and-compression/blob/6ee16da100cfad93efbd42374c194acd3884a297/avoiding-a-state/checks/triangle.py) finite replays matched the reference logs. The Lean replays below cover this repository. Su's separate Mathlib projects were not rebuilt here.

## Proof for two cycles

We prove a more general statement. Suppose a word $p$ of length at most $n$ sends the whole state set into $P\cup D$, where $P,D$ are disjoint, $q\in P$ and some input goes to $D$. Write $m=|D|$.

* For each $y\in P$ there is a word of length at most $n$ for which $y$ is the unique predecessor of $q$ in $P\cup D$.
* There is a list $G$ of $m$ words of length at most $n$. Each sends $P$ into $P$. For each $x\in D$, the list of outputs $xg$ over $g\in G$ contains each point of $D$ once.

Then the same bound holds with $s^2\ge m$. For a letter $a$ with two cycles, use $p=a^n$. If $q$ is outside its image we are done. Otherwise let $P$ be the cycle containing $q$ and $D$ the other cycle. Powers of $a$ give the individual tests on $P$ and the shifts of lengths zero through $m-1$ give $G$.

### Finding the first decrease

For $v=up$ with $|u|\le n$, let $e(v)$ count the inputs in $P$ sent to $D$ and $h(v)$ the inputs in $D$ sent to $P$. A shortest path from $q$ to an input that $p$ sends to $D$ gives some $e(v)>0$. At least $e(v)$ points of $P$ have no predecessor in $P$ under $v$.

Over all these words and all points in $P$ with no predecessor in $P$, let $b$ be the minimum number of predecessors in $D$. Thus $h(v)\ge b e(v)$ for every $v$. Follow a minimizing word by the individual test for the point it misses. The resulting suffix has length at most $3n$ and its predecessors of $q$ in $P\cup D$ are $b$ points of $D$. If $b=0$, prepend $p$ and finish.

For $b>0$ some word satisfies $h(v)>b e(v)$. To prove this, give mass $b$ to each point of $P$, one to each point of $D$ and zero elsewhere. Under equality every point of $P$ receives at least $b$ and the total it receives over $P$ is exactly $b|P|$. Thus the mass reaching $q$ is always $b$ if equality holds for every short test.

Let $r$ be this mass row, $M_u$ the transition matrix of $u$ acting on rows and $f$ the indicator column of inputs sent to $q$ by $p$. Some word $u$ gives $rM_uf\ne b$, since a reset followed by a path to an input sent to $D$ gives zero. For a shortest such word of length $l$, form a matrix indexed by $0\le i,j\le l$ with entry $rM_{a_i}M_{c_j}f-b$, where $a_i$ is its prefix of length $l-i$ and $c_j$ its suffix of length $j$. The matrix vanishes below the diagonal and has nonzero diagonal. Its rank is at most $n+1$ by adjoining a constant coordinate. Hence $l\le n$, proving the strict inequality for some short test.

### Eliminating the remaining predecessors

Let $T\subseteq D$ be all current predecessors of $q$ in $P\cup D$, of size $t>0$. For each $g\in G$, count the inputs sent into $T$ by $vg$, giving a score of one per input in $D$ and $t$ per input in $P$. The sum of these scores is

$$
t\big(m-h(v)+t e(v)\big).
$$

Each input sent to $D$ by $v$ contributes for exactly $t$ shifts. If $h(v)>te(v)$ the minimum score is less than $t$, so no input from $P$ contributes there. Prepend this minimizing block. Use the strict inequality first at $t=b$. For all later steps fix any $v$ with $e(v)>0$. Then the new count $t'$ satisfies

$$
t'<t,\qquad m(t-t')\ge t(b-t).
$$

To count steps, put $L(x)=\min(x,s)+2s-\lfloor 2m/\max(x,s)\rfloor$ for $0\le x\le m$. This nondecreasing integer lies in $[0,3s]$. If $x<y$ and $m(y-x)\ge x^2$, then $L(y)>L(x)$. For $x<s$ the first term increases. Otherwise $xy=x^2+x(y-x)\le2m(y-x)$, so the quotients differ by at least one. Consequently $L(t)+3s-L(b-t)$ drops at each step. Use $(x,y)=(t',t)$ for $t\le b-t$ and $(b-t,b-t')$ otherwise. At most $6s$ steps follow the first decrease. Each costs at most $3n$. Finally prepend $p$ to protect against all starting states. This gives $n+3n+3n+6s\cdot3n$ letters.

## Proof for more cycles

Write $c=d+1$ and let $p=a^n$ project onto the $r$ states $R$ on the cycles of the chosen letter $a$. Assume $q\in R$. Choose a multiset $U$ of words of length at most $n$.

1. Include one path between each ordered pair in $R$ and $r$ extra copies of each chosen path starting at $q$.
2. With $f$ as above, include words giving a basis among the columns $(M_uf,1)$ with $|u|\le n$.

Thus $N=|U|\le2r^2+n+1\le3nr$. Draw $u$ uniformly from $U$ and independently choose a shift $j$ by summing independent uniform offsets, one from zero through the length minus one for each cycle. The result is uniform modulo each length separately and $j<n$. The random word $V=upa^j$ has length at most $3n$. Its mean transition matrix on $R$ is positive. Since the extra paths reach every endpoint equally often and the last two factors permute $R$, each $y\in R$ satisfies $\Pr(qV=y)\ge1/(3n)$.

There is a stationary mass row constant on each cycle with positive integer entries at most $(3n^4)^d$. Indeed, let $l_i$ be cycle lengths and $A_{ij}$ count pairs $(x,u)$ with $x$ on cycle $i$ and $xup$ on cycle $j$. The positive stochastic matrix with entries $A_{ij}/(Nl_i)$ has a unique stationary probability row. Dividing its entries by $l_i$ gives weights per state satisfying $Nl_j w_j=\sum_i A_{ij}w_i$. The final shift ensures stationarity on individual states. The system has rank $d$. Signed maximal minors of $d$ independent rows give, up to sign, positive integer weights bounded by $d!(Nn)^d\le(3n^4)^d$.

Put $K=w(q)$. Some basis word changes the mass at $q$ after projection, by the shortest-discrepancy argument above with the new row and $K$ in place of $b$. The shift zero has positive probability. Thus the mass under $V$ has mean $K$ and is nonconstant. Start with a choice taking it below $K$.

For a suffix whose predecessor set $T\subseteq R$ has mass $W<K$, prepend a block minimizing the new mass $W'$. The mean is $W$ and on the event $qV\in T$ the new mass is at least $K$. Therefore

$$
K-W'\ge(1+|T|/(3n))(K-W).
$$

At nonempty steps the mass strictly decreases and $T$ misses the cycle of $q$. For an integer $1\le k\le n$, the steps with $0<|T|<k$ have distinct count vectors on the $d$ other cycles. There are at most $\binom{k+d-1}{d}$ such vectors. Steps with at least $k$ predecessors multiply the positive integer gap by at least $1+k/(3n)$, and the gap never exceeds $K$. There are at most $6n\log(K)/k$ of these steps. Prepending $p$ finishes the proof. Choosing $k$ of order $(n\log n)^{1/(d+1)}$ gives the claimed estimate for fixed $c$.

## Reproducible checks

Run the following from this directory in the repository with Python 3.10 or later and Lean 4.19.0. The Python programs use the standard library. Set `LEAN_BIN` to the absolute path of the Lean executable if necessary.

```sh
python3 -IB search.py
python3 -IB certificate.py | diff -u certificates.json -
python3 -IB mixed.py | diff -u mixed.json -
python3 -IB interleaved.py | diff -u interleaved.json -
python3 -IB sparse.py | diff -u sparse.json -
python3 -IB selector.py | diff -u selector.json -
sh lean/replay.sh
sh ramp/replay.sh
sh relay/replay.sh
sh cascade/replay.sh
sh returns/replay.sh
```

* [Acceptance.lean](lean/Acceptance.lean) checks the binary theorem in terms of total rows, reachability, a reset word and avoidance. The two disjoint cycles and entry into their union after $n$ steps are explicit hypotheses. [Frame.lean](lean/Frame.lean), [Gates.lean](lean/Gates.lean), [Contraction.lean](lean/Contraction.lean), [Discrepancy.lean](lean/Discrepancy.lean) and [Progress.lean](lean/Progress.lean) prove the projection result, discrepancy and step count. The axiom check permits only the standard Lean dependencies listed in [axioms.txt](lean/axioms.txt).
* [Weighted.lean](lean/Weighted.lean) checks the finite descent given the averaging and sampling identities, a first discrepancy, a list of possible small masses and a finite power inequality for the proposed step budget. The stationary construction, determinant bound, profile count and asymptotic estimates have the written proof above.
* [Interleaved.lean](lean/Interleaved.lean) checks the rounded argument when the surviving sets can switch between the two charges. [Sparse.lean](lean/Sparse.lean) checks descent from bounds on the probability of a mass deficit at individual points. The two notes give the construction of the sampling laws and explain the finite assumptions.
* [Selector.lean](lean/Selector.lean) proves the implications from a decoder to avoidance, connectivity and synchronization. The [construction](selector.md) and [checker](selector.py) give the concrete encodings.
* [certificate.py](certificate.py) constructs and replays words on 4,717 qualifying tables. This includes exhaustive enumeration through four states up to letter interchange and a seeded sample through twelve. On the [20,481-state table](../resolution/dfa.json.gz), it independently verifies the sequence $256,128,64,32,0$ and a 46,099-letter word whose image is $\{1,501,10241\}$. This is a witness. The [shortest length](../minimum/) is 45,863.
* [mixed.py](mixed.py) constructs stationary weights with rational arithmetic and checks the binomial count, gap growth and constructed words for 2,708 seeded target and letter cases plus three examples. The [seven-state example](mixed.json) has successive masses $7628,7557,2930,0$, even though the first step increases the number of predecessors from one to two.
* [search.py](search.py) uses forward and reverse subset searches and tests exact block budgets. For the seven-state example there is no strictly decreasing path when initial words have length at most one and blocks have length at most seven. Relaxing those budgets works. The [infinite obstruction](cascade/) handles arbitrary fixed linear budgets with the stated decrement.
