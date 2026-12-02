# Two intervals of agreement

Let the binary length be $2m$, with $m>1$ odd. Normalize the agreement set $S$ to contain zero. If $S$ consists of exactly two runs of consecutive positions, its three switches are symmetric about $m$. Thus for some $1\le y<m$, with $x=m-y$, the two runs are $[0,x)$ and $[m,m+y)$.

**Parity classification.** A second mirror selector $T$ satisfying the [ordinary selector equation](odd-fold.md) exists exactly when $y$ is odd and $4y$ divides $m-1$. In particular the first run has length at least $3y+1$. If $m=4y+1$ and $y>1$, the integer sign equations exclude a Golay pair. For $y=1$ the separate [near-interval theorem](near-interval.md) gives the only possible odd half-lengths, 5 and 13.

## The folded boundary

All bits in this proof are in the field of two elements. Let $J=1+z+\cdots+z^{2m-1}$. The equation is $ST=J(S\cap T)+z^{2m-1}$, and both selectors plus their full-width reversals equal $J$. Write $w_i=T_i$ for $0\le i<m$. The folded bits $E_i=T_i+T_{m+i}=1+w_i+w_{m-1-i}$ are symmetric. For $0\le j<2m$, multiplying the ordinary equation by $1+z$ gives
$$
 (1+S_j)T_j+T_{j-x}+T_{j-m}+T_{j-m-y}=[j=2m-1],
$$
with zero outside the original support. In particular $w_{x+i}=w_i$ for $0\le i<y$. Thus the first $y$ entries of $E$ form a palindrome, since $E_i=1+w_i+w_{y-1-i}$ there.

Reduce the original equation modulo $1+z^m$. The two folds multiply to $z^{-1}$ there. Multiplying the fold of $S$ by $1+z$ gives $z^y+z^{-y}$, so
$$ (z^y+z^{-y})E=1+z^{-1}\pmod{1+z^m}. $$
Write subscripts cyclically and put $G_i=E_i+E_{i-y}$. Global symmetry and the initial palindrome give $G_i=0$ for $0\le i<y$. The last displayed equation gives $G_{i+y}+G_i=[i=0]+[i=m-1]$. Summing around the orbit of zero under addition of $y$ shows it also contains $m-1$, so $\gcd(y,m)=1$. Starting from $G_0=0$, the sites $y,2y,\ldots$ in this orbit are occupied up to and including $m-1$. A wrap before reaching $m-1$ would land in the forbidden interval $[0,y)$. Hence $m=qy+1$, and the occupied sites are exactly $y,2y,\ldots,qy$. Their number $q$ is even, since $G$ is a word plus a cyclic translate of itself.

On every nonzero residue $t$ modulo $y$, $E_{jy+t}$ is a constant. On residue zero it alternates starting with $e=E_0$. For $y>1$ the equalities $G_t=0$ for $0\le t<y$ identify all the residue constants with $e$: for $t<y-1$ they compare $E_t$ with $E_{(q-1)y+t+1}$, and for $t=y-1$ with $E_{qy}=e$. Thus
$$ E_i=e+[i=jy\text{ with }j\text{ odd}]. $$
This also holds for $y=1$. Since $T$ is a mirror selector of odd weight $m$, $E$ has odd weight. Writing $q=2k$ gives $e=1+k$ in the field.

## The first-half bits

As $q\ge2$, one has $x\ge y$. The coefficient equation in the first section, for $j=m+i$, gives
$$
\begin{array}{ll}
 w_{i+y}=w_i & (0\le i<y),\\
 w_{i+y}+w_{i-y}=E_i &(y\le i<x),\\
 w_i+w_{i-y}=[i=m-1] &(x\le i<m).
\end{array}
$$
In the last line the reflected bits cancel by $w_{x+i}=w_i$ on the initial $y$ positions. Write $a_t=w_t$ for $0\le t<y$. The first two lines give, at every index below $m$,
$$
 w_{jy+t}=a_t+\lfloor j/2\rfloor e\quad(0<t<y),\qquad
 w_{2by}=a_0+b(e+1),\quad w_{(2b+1)y}=a_0+be.
$$
The boundary $w_{x+t}=w_t$ at $t<y-1$ now gives $a_{t+1}=a_t+(k-1)e=a_t+e$. At $t=y-1$ it gives $a_{y-1}=a_0+k(e+1)=a_0+k$. Hence $(y-1)e=k$ in the field. If $k$ is odd, $e=0$, a contradiction. If $k$ is even, $e=1$ and $y$ is odd, proving necessity.

Conversely, suppose $4y\mid m-1$ with $y$ odd. Set $e=1$, $a_t=1+t\bmod 2$, use the displayed formulas for $w$, and extend by the mirror rule. At $i=jy$ the folded bit $1+w_i+w_{m-1-i}$ is one for even $j$ and zero for odd $j$. For $i=jy+t$ with $t>0$, its reflection is $(q-j-1)y+y-t$ and the bit is one. The formulas therefore satisfy the first two coefficient ranges. In the last range, consecutive block values at positive residues agree, while $w_{qy}+w_{(q-1)y}=1$. They also give $w_{x+t}=w_t$ at every $t<y$. This proves the first $2m$ coefficients of $(1+z)(ST+J(S\cap T)+z^{2m-1})$ vanish. The expression is reciprocal in width $4m$ because $S^*=S+J$, $T^*=T+J$, and $(S\cap T)^*=J+S+T+(S\cap T)$. Its other half vanishes, proving sufficiency.

## An integer obstruction when $m=4y+1$

For each positive lag $b$, take the edges $(i,i+b)$ whose two endpoints both belong to $S\cap T$ or both belong to $S\setminus T$. By the signed-row reduction their signed edge products must sum to zero. For $y\ge3$ odd and $m=4y+1$, the explicit first-half word above gives these complete edge lists:

| Lag | Edges |
| --- | --- |
| $2y$ | $(0,2y),(3y,5y)$ |
| $3y-1$ | $(1,3y),(2y,5y-1)$ |
| $5y-1$ | $(0,5y-1),(1,5y)$ |

For example, the support colors at $i=jy+t$ in the first run, up to exchange, are alternating in $t$ on the first two blocks. On the third block the color at $t=0$ is unchanged and all positive residues switch. On the final run $4y+1,\ldots,5y$ the color is the opposite of the color at the reflected point in the first block, by the explicit mirror word. Substitution gives the table. Each lag would require opposite edge products, giving total product $-1$. Every vertex in the six edges occurs twice, so their total product is $+1$. This contradiction excludes the whole subfamily.

The [reference check](two_intervals.py) compares the criterion with polynomial inversion and tests the constructed selector by ordinary multiplication. The symbolic argument covers arbitrary odd half-length. Except for the stated sign obstructions, having a parity partition leaves the sign problem open.

## Even half-lengths

Now let $m$ be even, keep $x=m-y$, and put $g=\gcd(m,y)$, $M=m/g$, $Y=y/g$. The ordinary identity is $ST=J(S\cap T)$ with zero correction. The complete list of partners is as follows.

* If $Y=1$ and $M\equiv2\pmod4$, choose an arbitrary $g$-bit block $A$ with first bit one. Write $B=1+A^{\rm rev}$ coefficientwise. Repeat the four blocks $A,A,B,B$ to fill the $2m$ positions.
* In every other case, the partners are exactly the mirror selectors of period dividing $g$. Such a selector exists precisely for even $g$.

Consequently the two-interval agreements of an even half-length with $g=2$ always force descent to $m$ in a genuine pair. In the second case the other selector is alternating. In the first case it has period eight with an odd number of repeats, so the [period-eight parity classification](lean/odd-period-supports.md) forces a regular selector. In each case the ordinary lag compression gives a binary Golay pair at half the original length.

To prove the list, use the same folded calculation with zero instead of $z^{-1}$ on the right. Then $G_{i+y}=G_i$ and $G_i=0$ on the first $y$ positions. Every orbit meets these positions, so $G$ vanishes everywhere. Hence $E$ is constant on each residue modulo $g$. Denote this bit by $e_a$ on residue $a$ and write $b_j=w_{a+gj}$ there. In this paragraph, all positions within one residue are measured on the shortened scale. The boundary $w_{x+i}=w_i$ identifies the first $Y$ and last $Y$ bits of each such sequence (in their original order).

If $y>x$, the equations at $m+i$ for $0\le i<x$ identify $w_{i+y}=w_i$. Together with the boundary this gives cyclic period $g$. For $x\le i<y$ they require $1+w_{2m-1-i-y}=w_i$. This range includes a representative of each residue modulo $g$, giving $e_a=0$ for every $a$.

If $y\le x$, the first two ranges of the odd-half proof carry over. On each residue, for $0\le t<Y$ and $jY+t<M$, they give $b_{jY+t}=b_t+\lfloor j/2\rfloor e_a$. The last range says $b_i=b_{i-Y}$ for $M-Y\le i<M$. If $Y>1$, coprimality of $M,Y$ makes that range cross two consecutive $Y$-blocks. In one of them $\lfloor j/2\rfloor$ differs in parity from $\lfloor(j-1)/2\rfloor$, forcing $e_a=0$. The pattern is now periodic with period $Y$ on that residue; matching its first and last $Y$ entries forces cyclic period $\gcd(Y,M)=1$. Thus the entire selector has period dividing $g$. The same conclusion holds for $Y=1$ and $e_a=0$. For $Y=1$ and $e_a=1$, the boundary and last range require $b_{M-1}=b_0$ and $b_{M-1}=b_{M-2}$. Substitution gives exactly $M\equiv2\pmod4$.

In the exceptional case the mirror rule reads $e_a=1+b_0+b'_0$, where $b'_0=w_{g-1-a}$: the two floor terms at reflected sites add to $M/2-1$, which is even. The folded partner therefore extends the first half by a bit change $e_a$ in each residue. This is exactly the stated four-block word. Conversely these bits satisfy each of the three coefficient ranges (with no endpoint correction); reciprocity again proves the ordinary equality. For the other case the mirror rule on a $g$-periodic word requires its $g$ bits to be reverse complements. Conversely every such word works: $S=J_g(z)S_0(z^g)$ and $T=T_0(z)J_{2m/g}(z^g)$ give $S\cap T=T_0(z)S_0(z^g)$, where $J_b=1+\cdots+z^{b-1}$.

The script compares the predicted partner dimension, including inconsistent affine systems, with full-polynomial Gaussian elimination on 1,024 even-half test instances through $m=64$.

## The next integer obstruction

For $m=8y+1$ all odd $y>1$ are also excluded. Use the following lags, with each ordered pair $(a,b)$ denoting $ay+b$:
$$
 (2,-1),(2,1),(3,-1),(3,1),(4,1),(5,-1),(5,1),(8,-1),(8,0),(8,2),(9,-1).
$$
For odd $y\ge3$ their respective same-color edge counts are
$$
6y-6,\ 6y-6,\ 2y+2,\ 2y,\ 4,\ 2y,\ 2y,\ 2,\ y-1,\ y-1,\ 2 .
$$
Every vertex has even degree across the selected edges. Each lag must have half its edges negative, requiring an odd total number of negative edges since the grand total is $22y-4\equiv2\pmod4$. Multiplying vertex signs along an even-degree graph gives a positive total product, a contradiction.

Here is a finite verification of the counts and incidences that covers all $y$. Represent a vertex by $jy+t$, $0\le t<y$. Its color or absence is determined by $j$, whether $t=0$, and the parity of $t$, by the first-half formula and the mirror rule on the final run. The range $0\le jy+t\le9y$ suffices. For a selected lag $ay+b$, $|b|\le2$, the neighbor's block index and whether its residue is zero are fixed by $j,t$ in each of the five boundary classes $t=0,1,2,y-2,y-1$. On $3\le t\le y-3$ they depend only on $j$ and the parity of $t$. The same holds for negative lags. For odd $y\ge9$ both interior parities occur, and replacing $y$ by $y+2$ adds one site of each interior type per complete block. Thus the incidence parity for each site type stays fixed, and each edge count is affine in $(y-9)/2$. Checking $y=9,11$ determines all these affine counts and every incidence parity. The smaller values $3,5,7$ are checked directly by the same program. [Executable verification](two_intervals.py)

The [integer endpoint theorem](two-interval-endpoints.md) constrains the first and last signed blocks for every $m=4ky+1$. A full sign classification of the remaining blocks is open.

The [sign classification for $m=4ky+1$ and $1\le k\le6$](two-interval-rigidity.md) handles every odd gap in those six families.

For every fixed $k$, [the general bound on gap width](two-interval-operator.md) leaves only finitely many possible odd $y$. It gives $y\log y=O(m)$ for this agreement shape.

A [contiguous internal gap of three](two-interval-three.md) is excluded at every length for this two-interval support.
