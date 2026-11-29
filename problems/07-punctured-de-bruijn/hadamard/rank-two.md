# Quadratic feedback of rank two

Suppose the feedback function on the tail of a window has algebraic degree two and its polar bilinear form has rank two. Then
$$
g(y)=c\cdot y+(a\cdot y)(b\cdot y)
$$
for independent masks $a,b$ and some mask $c$. The polar form of the product has row space $\langle a,b\rangle$. A rank-two alternating form over $\mathbb F_2$ is determined by its row space because the change-of-basis determinant in dimension two is always $1$. Subtracting a product with the given row space leaves a linear function, since $g(0)=0$. Thus enumerating one ordered basis per two-dimensional subspace and all $c$ covers these feedback tables without repetition.

## Signed return paths

Use the Walsh operator from the [transition note](README.md). The Walsh transform of $(-1)^g$ is supported on the affine plane $P=c+\langle a,b\rangle$. In particular
$$
G(c+i a+j b)=\tfrac12(-1)^{ij},\qquad i,j\in\mathbb F_2.
$$
Indeed the two independent linear bits $(a\cdot y,b\cdot y)$ are uniform and the two-bit transform of $(-1)^{uv}$ has the displayed four values. Therefore lag $n$ is ideal precisely when $0\notin P$.

At lag $n+1$, returns are indexed by masks $u\in\mathbb F_2^{n-2}$ with $(u,1)\in P$ and $(1,u)\in P$. This is an affine solution set when nonempty, and it has size at most two. If it had four members, both slices would exhaust $P$ and rotating $(u,1)$ to $(1,u)$ would preserve $P$. The first bit is $1$ throughout $P$, so rotation invariance would force every bit to be $1$ throughout $P$, contrary to $\dim P=2$. A unique return forces $C(n+1)+1=\pm q/4$. Two returns require opposite signs for ideal correlation.

At lag $n+r$, start the path from mask $(0,\ldots,0,1)$ after the first $n-1$ deterministic shifts. At each of the remaining $r+1$ steps, a mask with final bit zero shifts deterministically. A mask with final bit one shifts, resets the first bit to one, and adds a member of $P$ in the tail. Its extra weight is $(-1)^{ij}/2$ for the chosen $c+i a+j b$. To test a fixed schedule of these choices, prescribe its outgoing final bits and the final return to $(1,0,\ldots,0)$. The constraints on the pairs $(i,j)$ are affine over $\mathbb F_2$, because the Walsh mask update with a prescribed final bit is affine. The schedule gives a quadratic signed sum on this affine solution set, multiplied by $2^{-h}$ when it has $h$ steps at which the final bit is one. Its phase is the sum of the products $ij$.

At lag $n+2$ there are two schedules that can return, according to whether the middle step has final bit zero or one. Put $m=n-1$ and let $\varepsilon(v)=2G(v)$ for $v\in P$, and zero otherwise. With $v,w$ tail masks indexed from $0$ to $m-1$, the exact coefficient is
$$
\begin{aligned}
\frac{8(C(n+2)+1)}{q}
={}&2\sum_{p\in\mathbb F_2^{m-2}}\varepsilon(p,1,0)\varepsilon(0,1,p)\\
&+\sum_{\substack{v,w\in P\\v_{m-1}=1,\;v_{m-2}+w_{m-1}=1}}
\varepsilon(v)\varepsilon(w)\varepsilon(1,1+w_0,v_0+w_1,\ldots,v_{m-3}+w_{m-2}).
\end{aligned}
$$
In the first schedule, the first injection is $(p,1,0)$. Two shifts before the final injection produce the required tail correction $(0,1,p)$. In the second schedule, the first two injections are $v,w$ and the stated bit constraint allows the third. The expression is meaningful for $n\ge3$, with the indicated tail segments empty when $m=2$.

This gives a parity obstruction. Multiply the return coefficient by $2^{r+1}$. Every schedule except the one with all $r+1$ final bits equal to one contributes an even integer. The remaining schedule contributes an odd integer if and only if its affine system has one solution. In this case the signed correlation must fail. The test can only give a parity obstruction for $r\le n-3$. Indeed the all-ones schedule has $2(r+1)$ free input bits before constraints, at most $r$ intermediate final-bit constraints, and at most $n-1$ final-mask constraints because the first return bit is already one. For $r>n-3$ a nonempty solution space therefore has positive dimension. The other signed contributions still determine the exact return coefficient.

If several paths occur in a fixed schedule, their signed sum can be evaluated by quadratic-form elimination. For a $d$-dimensional affine solution space, identify it with a vector space and let $B$ be the polar form of its quadratic phase $Q$. Translate the phase to have zero constant term, keeping an external sign if needed. If there is a radical vector $z$ with $Q(z)=1$, translation by $z$ cancels the sum. Otherwise let $\operatorname{rank}B=2e$. Squaring the sum and grouping pairs by their sum $z$ gives
$$
\left(\sum_x(-1)^{Q(x)}\right)^2
=\sum_z(-1)^{Q(z)}\sum_x(-1)^{B(x,z)}
=2^{2d-2e}.
$$
The sign can be obtained by eliminating nonsingular pairs in the quadratic form. The finite checker instead propagates integer Walsh coefficients directly, scaling each update after the first $n-1$ by two.

## Exact finite checks

The checker enumerates the rank-two tables, retains exactly those whose orbit at state $1$ visits all nonzero states, and tests correlations by Hamming distance. It cross-checks lags from $n$ through $n+4$, or through the last independent lag if earlier, against the signed Walsh transfer. It also checks the doubling multiplier condition by independent index arithmetic. If $D$ is the support of the ones and $2D=D+t$, the sum of positions gives $t|D|\equiv\sum D\pmod{N}$. Here $|D|=q/2$ has inverse $2$ modulo $N$, so only one translation needs to be tested.

Across orders four through nine, none of the punctured rank-two registers admits the doubling multiplier. The order-nine search finds two rank-two punctured cycles that pass through lag $24$ and first fail at lag $25$. One has $(a,b,c)=(17,68,84)$ and $C(25)=15$. The order-eight search finds six that pass through lag $17$ and first fail at lag $18$. These witnesses rule out restricting the exact return test to lags through $2n$ in this subclass. The [saved output](rank-two-results.txt) gives the counts and witnesses. A triple $(a,b,c)$ uses each mask with its first tail coordinate in the low bit.

Reproduce with
```sh
c++ -std=c++20 -O3 -Wall -Wextra -pedantic rank_two.cpp -o /tmp/punctured-rank-two
/tmp/punctured-rank-two 9
```
The parity obstruction and the signed-sum formula do not by themselves exclude rank-two feedback at arbitrary order.

## A spectral criterion for prime order

Let $n$ be prime and fix a primitive $\alpha\in\mathbb F_{2^n}$. Write $s_i=f(\alpha^i)$ and take the unique representative $f(X)=\sum_{e=0}^{N-1}f_eX^e$ modulo $X^N-1$. Let $S=\{e:f_e\ne0\}$. For a punctured sequence with $n\ge2$ the constant coefficient is zero, because summing $f$ over all nonzero field points gives $f_0$ and the binary weight is even. The binary-valued identity $f(X)^2=f(X)$ modulo $X^N-1$ gives $f_{2e}=f_e^2$, so $S$ is a union of doubling orbits.

For distinct $e,f\in S$ put an edge between them if $e+f$ is outside $S$ and has exactly one unordered representation as a sum of two distinct members of $S$. All indices are taken modulo $N$.

**Claim.** If a connected component of this graph contains two distinct members of the same doubling orbit, then the punctured sequence cannot have rank-two quadratic feedback.

For the proof, a quadratic feedback as above gives a recurrence
$$
P(D)s=(A(D)s)(B(D)s)
$$
for the forward shift $D$, with multiplication on the right pointwise. Here $A$ and $B$ are the polynomials coding the two independent linear forms on the tail. Their degrees are at most $n-1$, and they are distinct and nonzero. The left side has spectral support contained in $S$, because the shift multiplies the coefficient at $e$ by $\alpha^e$. On the right, the diagonal products have indices $2e\in S$. At an edge with sum $k$ outside $S$, the only remaining contributions to the coefficient at $k$ are
$$
f_e f_f\big(A(\alpha^e)B(\alpha^f)+A(\alpha^f)B(\alpha^e)\big).
$$
The coefficient must vanish. Since $n$ is prime, $\alpha^e$ has degree $n$ for every $e\in S$. Indeed it lies in no proper subfield since $\alpha^e\ne1$. Neither polynomial can vanish at it. Thus the nonzero ratios $A(\alpha^e)/B(\alpha^e)$ agree along edges, and hence throughout each component. If $e$ and $2^j e$ occur in the same component for $0<j<n$, the common ratio is fixed by raising to power $2^j$. The fixed field is $\mathbb F_2$ because $\gcd(n,j)=1$, so the ratio must be $1$. The nonzero polynomial $A+B$ of degree at most $n-1$ then vanishes at a point of degree $n$, a contradiction.

A single edge whose endpoints lie in the same doubling orbit therefore suffices. Each of the nine ideal supports through five trace terms printed in the [order-eleven sparse search](../sparse11/search-results.txt) has such an edge. The graph criterion uses neither the correlation nor the multiplier theorem. It can reject rank-two feedback if the spectral support is known, while dense supports can lack the required unique sums.
