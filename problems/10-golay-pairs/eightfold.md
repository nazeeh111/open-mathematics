# Agreement selectors at lengths divisible by eight

At length 136, the test below leaves **69,524,783,104 distinct normalized first selectors** to consider. Each binary Golay pair of that length would give a selector in this set after negating or reversing a row. The count is a search bound. The remaining selectors have not been exhausted by this argument.

## An integer condition at the root 1

Let $J_d=1+z+\cdots+z^{d-1}$. For a binary Golay pair $X,Y$ of length $n$, let $S$ indicate agreement with $Y$, and $T$ agreement with its reversal. Both are mirror selectors, choosing one member of each pair of reflected positions. Write $V=S\cap T$. For $4\mid n$ the ordinary polynomial identity in $\mathbb F_2[z]$ is $ST=J_nV$. In the signed reduction, $V$ and $U=S\setminus V$ are the disjoint supports of two ternary polynomials whose combined Laurent norm is $n/2$. These facts follow from the [two-selector reduction](paper.pdf).

Suppose $8\mid n$. Evaluating the signed norm at 1 expresses $n/2$ as the sum of the squares of two integers. Since $4\mid n/2$, both integers are even. In particular $|V|$ is even, so $1+z$ divides $V$. Put $q_0=2^{v_2(n)}$ and denote the order at $1+z$ by $e(\cdot)$. Since $e(J_n)=q_0-1$,
$$
e(S)+e(T)\ge q_0 .
$$

For either selector $D$, write $D=(1+z)^e L$ with $L(1)=1$. Its full-width reversal $D^*=z^{n-1}D(z^{-1})$ has the same order. In $D+D^*=J_n$ the leading terms at 1 cancel, so $e\le q_0-2$. If $e$ is even, the derivative at 1 of $L(z)+z^{n-1-e}L(z^{-1})$ is 1: the two derivative terms in $L$ cancel and $n-1-e$ is odd. In that case $e+1=e(J_n)$, hence $e=q_0-2$. The sum bound now gives $e(S),e(T)\ge2$. Since $q_0\ge8$, neither order can equal two.

Thus **both selectors are divisible by $(1+z)^3$**. Equivalently, for each selector, its four position counts modulo four all have the same parity: its four-term fold modulo $1+z^4=(1+z)^4$ is either zero or $1+z+z^2+z^3$. At $n=8p$ for odd $p$, the possible orders are 3, 5 and 6, with sum at least 8.

## The central case at $n=8p$

Let $p\ge3$ be odd, $H=J_p$, $K=1+z^{4p}$, and $J=J_{4p}$. Then $J_n=KJ=(1+z)^7H^8$, and $H$ is squarefree. Suppose **each irreducible factor of $H$ occurs to order exactly four in each of $S,T$**. We show that either a binary Golay pair of length $4p$ exists, or the assumed selectors are impossible.

Since $J=(1+z)^3H^4$ divides both selectors and $K=(1+z)J$, the residue of either selector modulo $K$ is zero or $J$. Equivalently, its two halves repeat or are complements. A selector with complementary halves has the form $KB+z^{4p}J$ with $\deg B<4p$, and has order exactly three at $1+z$. The two selectors cannot both have complementary halves, by the sum bound. Reversing $Y$ exchanges the selectors. Take $S=KA$, so $A$ is a mirror selector of length $4p$. Exact order four at each factor of $H$ implies $\gcd(A,H)=1$.

* If $T=KB$ repeats its first half, then $V=KC$ with $C=A\cap B$, and $ST=J_nV$ gives $AB=JC$. Both nonzero factors $A,B$ are coprime to $H$, but $H\mid J$ and $H$ has positive degree. This is impossible.
* If $T=KB+z^{4p}J$, then $B$ is a palindrome of width $4p$. The lower half of $V$ is $C=A\cap B$, and its upper half is $A+C$. Thus $V=KC+z^{4p}A$. Substitution into $ST=J_nV$ cancels the terms $Kz^{4p}AJ$ and again gives $AB=JC$. Coprimality forces $H^4\mid B$. As $H^4=1+z^4+\cdots+z^{4(p-1)}$ and $\deg B<4p$, the bits of $B$ consist of a single four-bit block repeated $p$ times. Palindromicity leaves $0000,1111,1001,0110$.

For a constant block the support of $T$ is a full interval of length $4p$. With $T$ as agreement selector, the two common-support signed rows $(X+Y)/2$ and $((X-Y)/2)^*$ are complementary. Translating their common interval gives a binary Golay pair of length $4p$. The last two blocks give complementary selectors, so it suffices to reject the one with first block $1001$. Negating one row exchanges agreement and disagreement.

### A six-lag certificate for the nonconstant block

In increasing index order, let $T=(1001)^p(0110)^p$, where superscripts here mean repetition of a bit string. Suppose $T$ is an agreement selector. Partition it into the two disjoint signed supports of the second half-split, and let $u_i$ indicate one part. At a positive lag $k$ let $E_k$ consist of edges $(i,i+k)$ with both ends in $T$. Exactly the same-part edges contribute $\pm1$ to the sparse correlation sum. Their number must be even, giving the necessary equation
$$
\sum_{(i,j)\in E_k}(u_i+u_j)=|E_k|\pmod 2 .
$$
Sum these equations for $k=2p-3,\ 2p-2,\ 2p,\ 2p+1,\ 2p+3,\ 6p-1$. Each vertex has even total incidence, but the number of edges is odd.

Here are the counts. Write $p=2q+1$ and number the occupied indices in each residue $r$ modulo four by $0\le j<p$. Their actual indices are $4(j+b_r)+r$ with $b_0=b_3=0$ and $b_1=b_2=p$. In the table $P_a$ and $S_a$ denote a prefix and suffix of length $q+a$ of these $p$ positions; a dash denotes the empty set. Entries in each cell follow the six lags in their stated order.

| $r$ | Has a forward neighbor | Has a backward neighbor | Forward edge count |
|---|---|---|---:|
| 0 | $P_2,P_1,S_0,P_1,S_1,P_1$ | $-,S_1,-,-,S_{-1},-$ | $6q+6$ |
| 1 | $-,P_1,-,-,P_0,-$ | $S_1,S_1,P_1,S_0,P_1,S_1$ | $2q+1$ |
| 2 | $P_1,P_1,-,P_0,-,-$ | $P_0,S_1,P_0,P_1,S_0,-$ | $3q+2$ |
| 3 | $S_0,P_1,S_1,S_1,P_{-1},-$ | $S_2,S_1,-,S_1,-,-$ | $5q+2$ |

For example, for displacement $d=4h+c$ the new residue is $r'=(r+c)\bmod4$. Its local index is $j+b_r-b_{r'}+h+\lfloor(r+c)/4\rfloor$. Requiring this to lie in $[0,p)$ gives the indicated intervals, including for negative displacements. In each table row every endpoint of a half-open interval occurs an even number of times across both directions, so the sum of the incidence indicators is zero modulo two. Summing the forward counts gives $16q+11$. This contradiction includes $p=3$: an interval of length $q-1=0$ is then empty and one of length $q+2=3$ fills the residue class.

As a general consequence, if $p$ is an odd prime for which $H=\Phi_p$ is irreducible over $\mathbb F_2$, the two orders at $H$ sum to at least eight. Unless the pair descends as above, one selector must be divisible by $H^5$. Together with $(1+z)^3$ this leaves at most $2^{\lceil(3p+2)/2\rceil-1}$ normalized masks, by the division count below.

## Counting the search at 136

Here $p=17$ and $H=fh$ has two distinct reciprocal irreducible factors of degree eight, since $2^4=-1\pmod {17}$ and $2$ has order eight. For a selector $D$ write $(e,a,b)$ for the exponents in $\gcd(D,J_{136})=(1+z)^e f^a h^b$. The nonlinear exponents are capped at eight. Across $S,T$, each corresponding pair of exponents sums to at least eight. Consequently either some selector has $a+b>8$, or both sums are eight and the nonlinear exponents are $(a,b)$ and $(8-a,8-b)=(b,a)$. In the latter case $(4,4)$ is the central case above. The published exclusion at length 68 removes its descent branch. For the other splits choose the orientation with $a>b$. Normalize the chosen selector to have constant bit one. Complementing replaces $D$ by $D+J_{136}$ and preserves its gcd. [Borwein and Ferguson, §7](https://www.norbertwiener.umd.edu/crowds/documents/borwein_ferguson.pdf)

To count distinct masks, fix a divisor $g=(1+z)^e f^a h^b$ of degree $d=e+8(a+b)$. Put $D=gA$. Since $g$ is reciprocal, the mirror equation becomes $A+A^*=J_{136}/g$ in width $w=136-d$. The quotient on the right is reciprocal. At odd width its middle coefficient must vanish for solvability; this coefficient equals its value at 1, so this fails exactly when $e=7$. At even width there is no middle coefficient. In the consistent cases, one bit is free per mirror pair and the middle bit, if any, is free. The normalization $A(0)=1$ removes one bit. Thus the divisibility count $C(e,a,b)$ is $2^{\lceil w/2\rceil-1}$ when consistent, and zero otherwise. Width one is inconsistent here. Set $C=0$ beyond the allowable exponent ranges.

For the **exact** gcd count take one forward difference in each coordinate: $(1-E_e)(1-E_a)(1-E_b)C$, where $E$ increments its subscript. The counts over the full divisor lattice sum to $2^{67}$, the number of normalized mirror selectors. Retaining the two classes above gives:

| Selector class | $e=3$ | $e=5$ | $e=6$ | Total |
|---|---:|---:|---:|---:|
| $a+b>8$ | 4,060,086,272 | 2,030,043,136 | 2,030,043,136 | 8,120,172,544 |
| $a+b=8$ and $a>b$ | 30,702,305,280 | 15,351,152,640 | 15,351,152,640 | 61,404,610,560 |
| **Total** | | | | **69,524,783,104** |

The [earlier factor search](even-factors.md) counts short-factor assignments and can encounter the same mask more than once. Here the retained exact-gcd classes count different first masks. Existence of a compatible second mask and signed rows still needs to be decided for each surviving case.

Run `python3 eightfold_counts.py` in this directory to verify the count and the symbolic interval table. The script checks the order of the affine interval endpoints on every integer region of $q\ge1$, and independently enumerates the actual edges at $p=3,5,17$. [Verification script](eightfold_counts.py)
