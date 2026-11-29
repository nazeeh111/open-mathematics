# Reverse-indicator dimension criterion

Let $Q$ be the state set, $n=|Q|\ge2$, and fix a target $q$. For each word $v$, let $f_v\in\mathbb{Q}^Q$ be the indicator of the preimage $v^{-1}(\{q\})$. Write $R_j=\operatorname{span}(\mathbf1,f_v:|v|\le j)$ and let $s_q$ be the least index with $R_{s_q}=R_{s_q+1}$. Define $T_q=1+s_q$.

These dimensions can be computed by applying each letter's pullback to a basis of the preceding space. Equality at consecutive stages gives a pullback-invariant space and ends the computation. The dimension starts at two and grows by at least one per step until then, so $T_q\le\dim R_{s_q}-1\le n-1$.

Let $h_q$ be the size of the common preimage of $q$ under the letters that move $q$. Such a letter exists by strong connectivity. For any word of length $\ell$ and rank $r\ge2$, a sufficient condition for the conjectured bound for $q$ is

$$
\ell+(r-2)T_q+h_q+1\le 2n-2.
$$

For rank one the sufficient condition is $\ell+1\le2n-2$.

## Proof

For a subset $S$, let $u_w$ be the row vector of multiplicities after applying $w$ to $S$. Suppose the multiplicity at $q$ stays one for every word of length at most $s_q+1$. For every letter $a$ and every $|v|\le s_q$, $u_\epsilon$ and $u_a$ have evaluation one on $f_v$, by applying $v$ and $av$, respectively. They also have the same total multiplicity. Hence all one-letter successors agree with the starting vector as functionals on $R_{s_q}$. A letter acts linearly on these functionals because its pullback preserves $R_{s_q}$. Induction now gives multiplicity one at $q$ for every word.

Synchronization followed, if needed, by movement of $q$ supplies an avoiding word from $S$, a contradiction. Thus some word of length at most $T_q$ has multiplicity at $q$ different from one. Multiplicity zero avoids $q$. Multiplicity at least two lowers the image size.

For a pair, consider a shortest avoiding path of length $d\ge2$. Its first $d-1$ images require at least two further steps and are distinct pairs of the form $\{q,y\}$. A singleton requiring at least two further steps is excluded by the existence of a letter moving $q$. Every moving letter sends each of those $y$ to $q$. Otherwise that letter would finish in one step. This implies $d-1\le h_q$. From an image of size $r$, at most $r-2$ avoid-or-compress phases suffice to finish or reach a pair or singleton. The stated criterion follows.

## Stabilization at depth one

If $R_1=R_2$, the conjectured bound holds for $q$ without an extra rank assumption. Let $r$ be the minimum letter rank. There is a nonpermutation letter by synchronization, so $r\le n-1$. A constant letter settles the case $r=1$ in at most two steps. For $r\ge2$, each moving letter has rank at least $r$ and hence at most $n-r+1$ preimages of $q$. Therefore $h_q\le n-r+1$. Applying a letter of minimum rank and then the criterion with $T_q\le2$ gives the bound
$$
1+2(r-2)+(n-r+1)+1=n+r-1\le 2n-2.
$$

## Rank four with no common predecessor

Suppose the minimum letter rank is four and $h_q=0$. If $\dim R_1\ge4$, the dimensions grow by at least one per stage until stabilization, so $T_q\le n-2$. The criterion gives $1+2(n-2)+1=2n-2$.

If $\dim R_1\le3$, the vectors in $R_1$ vanishing at $q$ form a space of dimension at most two. It contains the all-ones indicator on $Q\setminus\{q\}$ and all preimage indicators of the letters moving $q$. An empty preimage would immediately avoid $q$. Otherwise the zero intersection forces at least one nonempty proper fiber $F\subset Q\setminus\{q\}$. Its indicator and the all-ones indicator on $Q\setminus\{q\}$ span this two-dimensional space. Every Boolean vector in the space is constant on $F$ and on its complement in $Q\setminus\{q\}$. Since there is no common predecessor and no empty fiber, another moving letter has the complementary fiber.

Apply a rank-four letter first. If its image contains $q$, the multiplicities at $q$ after the two complementary letters sum to three, since every other state in the four-element image lies in exactly one of their fibers. One of the two letters therefore compresses the image to size at most three. One avoid-or-compress phase followed by pair avoidance gives a total of at most $1+1+(n-1)+1=n+2\le2n-2$, since synchronization and minimum rank four require $n\ge5$.

## Target-language quotient

The criterion can also be used on the DFA obtained by marking $q$ accepting and identifying states whose evaluations agree on every $f_v$. Agreement is preserved by letters. The class of $q$ is a singleton by evaluation at $f_\epsilon$. The quotient inherits strong connectivity and synchronization, and avoidance from the full set is exactly equivalent for every word. Thus the bound on the shortest avoiding word obtained in the quotient applies to the original DFA. In particular, the established rank-three theorem applies if a letter has rank at most three in this quotient. The dimension criterion also applies directly to the original DFA.

## A rank-four example

The binary seven-state table below is strongly connected and synchronizing. The target is $4$.

| Letter | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| $a$ | 4 | 5 | 5 | 4 | 6 | 5 | 0 |
| $b$ | 3 | 5 | 0 | 1 | 6 | 2 | 4 |

The reverse-indicator dimensions are $2,4,5,6,7,7$, so $T_4=5$. Both letters move $4$, and their preimages of $4$ are disjoint, so $h_4=0$. The rank-four letter $a$ gives the certified bound $1+2\cdot5+1=12=2n-2$. Using $n-1$ in place of $T_4$ gives 14 even with the sharper pair bound. This example has neither a rank-three letter nor a rank-two word within the earlier cutoff $n+r-4=7$. Its shortest rank-two word has length eleven, and both states in the target's permutation orbit lie in the image of $a$. The exact avoidance distance is six.

Run the checker with the command below to reproduce the dimensions, the graph checks and the shortest lengths. It uses rational elimination and breadth-first search on subsets of the seven states.

    python3 verify.py

## Scope control

For the seven-state Černý automaton with $a=(0,1,2,3,4,5,0)$ and $b=(1,2,3,4,5,6,0)$, the same checker shows that target $1$ has $T_1=6$ and $h_1=1$. The shortest lengths for ranks $7,6,\ldots,1$ are $0,1,4,7,10,17,36$. Minimizing the criterion over all attainable ranks yields 18, above the conjectured bound of 12. The exact avoidance distance is three, witnessed by $abb$.
