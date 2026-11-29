# How often must a linear feedback rule fail?

Let $s$ satisfy both hypotheses at order $n$, put $N=2^n-1$, and fix any homogeneous linear prediction rule over the binary field on the preceding $n$ bits. Its **feedback defect** $d$ is the number of incorrect predictions in one period. This measures changes to the rule on register states. Changing the rule at a few states can change a large portion of the generated word.

**Theorem.** For $n\ge10$, every homogeneous linear rule with $d>0$ has $2n\,2^d\ge N$. In particular a putative nonlinear solution satisfies
$$d\ \ge\ 4\left\lceil \tfrac14\log_2\big(N/(2n)\big)\right\rceil$$
for every linear rule. Moreover at every $n\ge4$, defect four is impossible. Thus a single cross-join pair applied to a linear register cannot supply a counterexample: flipping feedback on two distinct nonzero suffixes changes the predicted bit at four visited states.

More generally, $r$ successive cross-join pairs change at most $4r$ state outputs in total, even if some changes cancel. Starting at any m-sequence, obtaining a nonlinear candidate at order $n\ge10$ would therefore require at least $\lceil\log_2(N/(2n))/4\rceil$ pairs, and at least two pairs at every order $n\ge4$. This counts operations, independent of how far the resulting word moves in ordinary Hamming distance.

## A sparse polynomial identity

Rotate the word into Hall multiplier normalization $s_{2t}=s_t$. This follows by applying the multiplier theorem to its zero set, a difference set of order $2^{n-2}$ and intersection number $2^{n-2}-1$ for $n\ge3$. Rotation preserves the defect of a fixed time-independent rule. [Multiplier theorem](https://doi.org/10.4153/CJM-1964-039-1)

In $R=\mathbb F_2[X]/(X^N-1)$ put $S=\sum_t s_tX^t$. Normalization gives $S^2=S$. Encode the rule by $P=1+\sum_{j=0}^{n-1}c_jX^{n-j}$, so that $E=PS$ records the error at its **predicted** position. Then
$$E^2=PE.$$
Write $A=\operatorname{supp} E$, $J=\operatorname{supp} P\subseteq[0,n]$. We identify integer positions with points of the circle $\mathbb R/N\mathbb Z$. The following lifting argument uses only this identity and $d=|A|>0$.

For each $a\in A$ the coefficient of $X^{2a}$ in $E^2$ is one, since doubling is a permutation of the integer positions. Thus choose $\phi(a)\in A$ and $j_a\in J$ with $2a=\phi(a)+j_a\pmod N$. Define
$$v_a=\sum_{k\ge0} j_{\phi^k(a)}2^{-k-1}\in[0,n],\qquad t_a=a-v_a\pmod N.$$
Then $2v_a=v_{\phi(a)}+j_a$ and $2t_a=t_{\phi(a)}$. All the $t_a$ lie on the grid of spacing $N/D$ for one integer $D\le 2^d$. Indeed, let $h$ be the maximum tail length in the finite functional graph of $\phi$, and let $m_1,\ldots,m_b$ be the lengths of all its cycles. Take $D=2^h\prod_i(2^{m_i}-1)$. Then $Dt_a=0$ on the circle. The longest tail and all cycles use disjoint vertices, so $h+\sum_i m_i\le d$.

Suppose $2n\,2^d<N$. The arcs $[t,t+2n]$ starting at distinct grid points are disjoint, including across a period boundary. Group $A$ by its occupied grid centers $t_a$, and denote the local pattern at $t$ by $F_t=\sum_{a:t_a=t}Y^{v_a}$. All offsets are rational by eventual periodicity of the digit sequence. Work in a polynomial ring in a common fractional power of $Y$, which is an integral domain. Locally $PE$ has polynomial $P(Y)F_t$ at $t$, whereas $E^2$ at center $t$ sums $F_u^2$ over occupied $u$ with $2u=t$. The arc length ensures ordinary polynomial equality in each such comparison. As $PF_t\ne0$, each occupied center has an occupied preimage under doubling. Doubling already maps this finite set to itself, so it permutes the centers. Consequently
$$P F_{2t}=F_t^2.$$
Iterating around a cycle of length $m$ gives $(F_t/P)^{2^m-1}=1$ in the rational function field over $\mathbb F_2$. Its only nonzero element of finite multiplicative order is 1 (write a reduced fraction and use unique factorization). Thus every cluster equals $P$. Since $0\in J$, each center is itself an integer position.

Let $B$ be the indicator polynomial of the centers. We have $E=PB$, $P(S+B)=0$ and $\mathrm{wt}(B)=d/|J|\le d$. The word $S+B$ obeys the chosen recurrence everywhere and differs from $S$ in at most $d$ positions. Its period divides $N$. At most $nd$ of the original length-$n$ windows are affected, so it has at least $N-nd$ distinct nonzero windows. For $n\ge10$, our small-defect assumption implies $d<n$ and $nd<n^2<2N/3$. A proper divisor of the odd number $N$ is at most $N/3$. Thus $S+B$ has full period $N$. An order-$n$ homogeneous register on a periodic orbit of length $N$ visits all nonzero states and gives an m-sequence. Its distance from $S$ is positive and at most $d<n$. But the [Hamming distance bound](../distance.md) gives distance at least $(\sqrt3-1)2^{n/2}/2>n$ for $n\ge10$ (check $n=10$, then use $\sqrt2>(n+1)/n$). This proves the stated threshold.

For $n\ge3$, all shifts of $S$ have weight $2^{n-1}$ divisible by four. The intersection of the supports of distinct shifts has size $2^{n-2}$, which is even. The span of the shifts is therefore a doubly even binary code: use $\mathrm{wt}(u+v)=\mathrm{wt}(u)+\mathrm{wt}(v)-2|u\cap v|$ and bilinearity modulo two. In particular $4\mid d$, giving the rounded bound.

## The four-error case

The same code is self-orthogonal. For $E$ of weight four this gives $E E^*=0$ in $R$, where the star inverts $X$. The six unoriented edges between points in $A$ can therefore be paired with equal differences up to sign. Each unoriented edge contributes once in each direction; odd $N$ separates the two directions of a nonzero difference.

No pair can be disjoint. If two disjoint edges have the same difference up to sign, the points are $b,b+u,b+v,b+u+v$. Then $E^*$ is a monomial times $E$, so $EE^*$ is a monomial times the nonzero $E^2$. Each pair thus has an incident center, the midpoint of its two outer points. The three centers are distinct, since a vertex has only three incident edges. Translate the uncentered vertex to zero. Each edge from zero to a center must be paired at that center with an edge to a second center. The three triangle edges must each be used once. This orients the triangle in a cycle and names its centers $a,2a,4a$, with $8a=a$. Thus all four errors lie in a single coset of a subgroup of order seven.

If $7\nmid N$ this is impossible. Otherwise $3\mid n$; for $n\ge4$ this gives $n\ge6$ and the subgroup index $N/7$ exceeds $n$. The translates $X^jE$, $j\in J$, now occupy disjoint cosets. Hence $\mathrm{wt}(PE)=4|J|$, whereas $\mathrm{wt}(E^2)=4$. It follows that $P=1$, which predicts constant zero and has $2^{n-1}>4$ errors. This contradiction completes the exclusion.

## Remaining gap

Every punctured candidate defines its feedback table on all nonzero states. A global proof along this route would need to place one linear prediction rule within the excluded range, or use the error identity at large defect to prove rigidity. Neither follows from the lifting argument: when centers are close their polynomial contributions can cancel between clusters. [Combinatorial Lean verification](lean/)

Run [check.py](check.py) with Python 3 to reproduce the four-point classification in small odd moduli and test the exact rational cluster reconstruction on two planted error patterns. The patterns test the lifting identity independently of the existence of a punctured candidate. For background on the register operation see [Mykkeltveit and Szmidt, *On cross joining de Bruijn sequences*](https://eprint.iacr.org/2013/760).
