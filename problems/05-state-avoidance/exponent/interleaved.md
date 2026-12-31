# Two large cycles and additional cyclic states

Let a letter $a$ have $d+1$ cycles, $d\ge2$, in an $n$-state complete strongly connected synchronizing automaton. For a target $q$ on a cycle, take the cycle of $q$ and one longest remaining cycle $C$. Let $k$ count the cyclic states on all the other cycles together. Arbitrary trees may lead into all these cycles. A target off the cycles is avoided by $a^n$.

**Theorem.** With $s=\lceil\sqrt{3n}\rceil$, there is an avoiding word of length at most
$$
 n+3n\left(1+6s+\lfloor12kd\log(9n^5)\rfloor\right).
$$
Thus the target exponent is at most $3/2+o(1)$ whenever $kd\le n^{1/2+o(1)}$. The argument does not constrain the ranks or support of the other letters. When all remaining cycles are fixed points this covers up to $n^{1/4+o(1)}$ of them. If all cycles have comparable macroscopic sizes this estimate need not give a saving.

## Choosing short words

Use $p=a^n$ and let $R=Qp$. Put $h=\lfloor n/k\rfloor$, $D=3n$. Assign each state $x$ on one of the $k$ extra positions sampling multiplicity $r(x)=h$. Assign every other cyclic state multiplicity one. These multiplicities prescribe lower bounds on the probability of reaching a state from $q$ and are separate from its stationary mass.

Begin with one shortest path between representatives of every ordered pair of cycles. Include words for a basis among the augmented columns $(M_u f,1)$, where $f$ indicates $p^{-1}\{q\}$ and $|u|\le n$. Here $M_u$ denotes the transition matrix acting on rows. Call the resulting multiset size $N_0\le(d+1)^2+n+1\le3n^2$. For each $x\in R$ add $N_0 r(x)$ copies of one shortest path from $q$ to $x$. Draw $u$ uniformly with these multiplicities. Their total is
$$N=N_0(1+\sum_{x\in R}r(x))\le3nN_0\le9n^3.$$

Use the block $V=upa^J$ where $J$ sums independent uniform offsets, one for each cycle, each running from zero through its length minus one. It has length at most $3n$. Projection permutes $R$ and the final shift is uniform within each cycle, so $\Pr(qV=x)\ge r(x)/D$. The [stationary construction](README.md) gives positive integer masses constant on each cycle. In detail, for cycles $C_i$, put $A_{ij}=\sum_u |C_i\cap (up)^{-1}C_j|$ using multiplicity. The positive stochastic matrix $A_{ij}/(N|C_i|)$ has a stationary probability row. Divide its components by the corresponding cycle sizes to obtain masses satisfying $N|C_j|w_j=\sum_i A_{ij} w_i$. The equation matrix has rank $d$, so signed maximal minors of $d$ independent rows give positive integer masses up to a common sign, bounded by $d!(Nn)^d\le(9n^5)^d$. Uniform final rotation gives stationarity at each state.

Write $K=w(q)$ and $c=w(x)$ for $x\in C$. As in the [discrepancy argument](README.md), a reset followed by a path to a point mapped by $p$ outside the target gives a discrepancy from mass $K$. A word of length at most $n$ already does so. The augmented basis and the positive probability of the zero shift give nonconstancy. The mean at $q$ is $K$, so begin with a block of predecessor mass less than $K$.

## Two charges on one trajectory

For a current suffix with predecessor set $T$ inside $R$, write $m=w(T)<K$ and $t=\sum_{x\in T}r(x)$. While $m>0$, prepend a block minimizing the resulting mass $j$. The new mass has mean $m$ before minimization. With probability at least $t/D$ it is at least $K$, since the new predecessor set then includes $q$. It follows that
$$ j<m,\qquad t(K-m)\le D(m-j). $$
In particular $T$ never contains any point on the cycle of $q$.

When $t\ge h$, the positive gap $K-m$ grows by a factor at least $1+h/D$. It never exceeds $K$. There are at most $2(D/h)\log K\le12 k d\log(9n^5)$ such steps.

When $t<h$, the set $T$ misses the extra cycles as well. Thus $m=ct$. The new set can meet those cycles immediately. To count steps despite this, use
$$
 H=\min(D,\lfloor K/c\rfloor),\qquad b=\lfloor m/c\rfloor,\qquad b'=\lfloor j/c\rfloor.
$$
Every step has $b'\le b$. On the present kind of step, $b=t\le H$, $b'<b$ and
$$
 c b(H-b)\le t(K-m)\le D(m-j)\le c D(b-b').
$$
The [integer potential](README.md) $L_D(x)=\min(x,s)+2s-\lfloor 2D/\max(x,s)\rfloor$ is nondecreasing and takes values in $[0,3s]$. Hence
$$
 L_D(b)+3s-L_D(\max(0,H-b))
$$
never increases. It drops strictly on the present kind of step by the two-end argument of that proof. At $b=H$ the second argument increases from zero and also gives strict progress. There are at most $6s$ such steps. The initial block and the final prepending of $p$ give the stated bound.

## Verification

[Interleaved.lean](lean/Interleaved.lean) proves the rounded progress inequality and the length theorem under the sampling, stationarity, first discrepancy and small-mass hypotheses, with a finite power inequality for the logarithmic budget. It allows a general list $R$ with the indicated repetitions. The construction of the law, determinant bound and comparison with logarithms above are written arguments. The source does not assert the unrestricted exponent.

Run the following from this directory with Lean 4.19.0 and Python 3.10 or later.

```sh
sh lean/replay.sh
python3 -IB interleaved.py | diff -u interleaved.json -
```

The two Lean reports list only standard dependencies. The arithmetic checks test 8,240 instances, including outcomes not divisible by the large cycle's mass. The table checks use 36 examples, four with tails, and test both kinds of step on 259 low-mass subsets in addition to replaying the constructed words. The enumeration includes transitions in both directions between sets meeting the extra cycles and those avoiding them. The [reference output](interleaved.json) displays the three longest traces by number of blocks.
