# Gordon–Mills–Welch and Welch–Gong families

The search checked 1,014,963 Gordon–Mills–Welch (GMW) cases and 63,014 Welch–Gong (WG) cases through degree 20. Each case is a family formula and a representative unit decimation. All GMW cases failed the punctured window condition. The only WG passes were the three degree-five WG-transform decimations, all m-sequences.

## Reproduce the search

```sh
c++ -std=c++20 -O3 -Wall -Wextra -pedantic search.cpp -o /tmp/punctured-families
/tmp/punctured-families 3 20 > search-results.txt
```

The program chooses the first odd monic binary modulus of degree $n$ for which $X$ has multiplicative order $2^n-1$. Every nonzero residue is then a power of $X$, so the modulus defines a field and $X$ is primitive. A primitive-element change is a unit decimation. For each sequence the program visits one representative from each orbit of units $d$ modulo $2^n-1$ under $d\mapsto 2d$ and $d\mapsto-d$. All the tested Boolean functions are invariant under squaring, and reversal preserves the cyclic window property and linear recurrence property. Changing the starting power only rotates the sequence. The scan rejects at the first zero or repeated window. A pass gives every nonzero word exactly once, so evaluating the next bit on the $n$ unit words gives the only possible linear feedback. Agreement on every cyclic window guarantees an m-sequence because the resulting linear shift cycles through all nonzero states.

For GMW, the scan visits every proper subfield degree $m\ge3$ dividing $n$, with $r$ a unit modulo $2^m-1$ outside the Frobenius orbit of $1$. It chooses one representative per doubling orbit for $r$, because the outer trace is invariant under squaring. Subfields of degrees one and two have only the linear orbit. For WG, the scan visits both the five-term trace and its translated transform for $5\le n\le20$ with $3\nmid n$. The code checks weights at every degree, verifies all nonzero-shift autocorrelations directly through $n=11$, and runs m-sequence controls through that degree. The source gives the WG autocorrelation property above that degree. [Gong and Youssef, equations (2) and (3) and Proposition 1](https://users.encs.concordia.ca/~youssef/Publications/Papers/Cryptographic%20properties%20of%20the%20Welch-Gong%20transformation%20sequence%20generators.pdf).

At $n=5$, the terms with exponent 11 cancel, leaving $g(x)=x+x^5+x^7$. The translation gives $g(x+1)+1=x+x^2+x^3+x^6+x^7$. Squaring invariance cancels the first two terms and the next two terms under the trace, leaving $\operatorname{Tr}(x^7)$. Since $\gcd(7,31)=1$, this is an m-sequence for each primitive choice of $\beta$.

## A projective obstruction for GMW

Let $K=\mathbb F_{2^n}$, $F=\mathbb F_q$ with $q=2^m$, and $k=n/m\ge2$. Write $T=\operatorname{Tr}_{K/F}$ and $t=\operatorname{Tr}_{F/\mathbb F_2}$. For a primitive $\beta\in K$ and $\gcd(r,q-1)=1$, the GMW sequence is $s_i=t(T(\beta^i)^r)$. For a nonzero shift, put $\gamma=\beta^j\ne1$. If $\gamma\notin F$, the two $F$-linear forms $T(x)$ and $T(\gamma x)$ are independent by the nondegeneracy of the trace pairing. Summing the sign of $t(T(x)^r)+t(T(\gamma x)^r)$ over $K$ gives zero because the pair of forms is uniform over $F^2$ and the trace power is balanced. If $\gamma\in F$, the exponent in the sign is $t((1+\gamma^r)T(x)^r)$. This is again balanced, since $1+\gamma^r\ne0$ and the $r$-th power permutes $F$. The omitted term at $x=0$ is $+1$, so the periodic autocorrelation is $-1$.

Define $U_i(x)=T(\beta^i x)^r$ for $0\le i<n$, and let $W(x)=(t(U_i(x)))_i$. The window condition is equivalent to $W$ being a bijection from $K$ to $\mathbb F_2^n$, since $W(0)=0$. On the $F$-line $F x$, the map is given by

$$
W(cx)=(t(c^r U_i(x)))_i.
$$

The image is a binary linear subspace because $c^r$ ranges over $F$. For distinct $F$-lines $F x,F y$, the sum of the two images is the image of the binary linear map

$$
(a,b)\longmapsto (t(aU_i(x)+bU_i(y)))_i.
$$

By nondegeneracy of the trace pairing, this map is injective exactly when the pairs $(U_i(x),U_i(y))$ span $F^2$ over $\mathbb F_2$. Thus the punctured window condition holds exactly when every pair of distinct $F$-lines passes this rank test. A nonzero kernel vector $(a,b)$ gives a collision $W(cx)=W(dy)$ by taking $c^r=a$ and $d^r=b$.

There is an equivalent condition on binary mask sums. For a nonzero mask $v=(v_i)$, let $Z_v$ count the projective points $F x$ on which $\sum_i v_i U_i(x)=0$. This is well-defined because rescaling $x$ by $c\in F^*$ scales the sum by $c^r$. On each punctured $F$-line, the sign sum for $v\cdot W$ equals $q-1$ on a counted point and $-1$ otherwise. The full Walsh sum at zero is

$$
\sum_{x\in K}(-1)^{v\cdot W(x)}
= q Z_v - \frac{q^k-1}{q-1}+1.
$$

A bijection makes this sum vanish for all $v\ne0$. Conversely, if all these sums vanish, Fourier inversion on $\mathbb F_2^n$ makes every fiber size one. The required projective zero count is therefore $(q^{k-1}-1)/(q-1)$ for every nonzero mask.

For $k=2$, a three-bit mask gives a short test. Write $\beta^2=A+B\beta$ with $A,B\in F$. The trace pairing identifies $K$ with $F^2$ via $x\mapsto(T(x),T(\beta x))$. Hence $v=(1,1,1,0,\ldots,0)$ requires

$$
s^r+u^r+(As+Bu)^r=0
$$

to have exactly one projective root $[s:u]\in\mathbb P^1(F)$.

For example, at $(n,m,r)=(6,3,3)$, take $\alpha=X\bmod(X^6+X+1)$ and encode field elements by their binary polynomial coefficients. The following values result from $A=\beta^9$ and $B=\beta+\beta^8$, where $\beta=\alpha^d$. Evaluating at $[1:u]$ for $u\in\{0,\alpha^{9j}:0\le j<7\}$ and at $[0:1]$ excludes all three decimation representatives with the same three-bit mask.

| $d$ | $A$ | $B$ | Finite roots $u$ | Root at $[0:1]$ |
|---:|---:|---:|:---|:---|
| 1 | 24 | 14 | 24, 22 | No |
| 5 | 25 | 15 | none | No |
| 11 | 22 | 1 | 24, 14 | Yes |
