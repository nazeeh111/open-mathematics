# Every fixed block count allows only finitely many odd gaps

**Theorem.** For every fixed positive integer $k$ there is an effectively computable upper bound on $y$ for a binary Golay pair with the two-interval agreement support of half-length $m=4ky+1$. Here $y$ is odd. This extends the [six explicit all-gap classifications](two-interval-rigidity.md) to a finiteness theorem in each remaining $k$. The general bound below grows rapidly with $k$ and does not give a uniform bound on both parameters.

## The interior difference operator

Use the five-layer lag-difference equations of the [window proof](two-interval-rigidity.md). At each folded interior radius there are $8k$ active site channels. Pair consecutive radii $2b,2b+1$ into a vector $x_b$ of $M=16k$ binary sign bits. The layer equations with these two center radii give a matrix $A(X)$ over $\mathbb F_2[X,X^{-1}]$, where $X x_b=x_{b+1}$. Only powers $X^{-1},1,X$ occur, since the radius differences are at most two. The right-hand sides are constant across complete interior radius pairs. The matrix uses just the two bulk templates, which can be generated at $y_0=15$ by taking the equations at odd radius 3 and even radius 4. In assembling a row from center radius $r$, a site at radius $r'$ contributes to the column with parity $r'\bmod2$ and scalar $X^{\lfloor r'/2\rfloor-\lfloor r/2\rfloor}$. This formal two-step translation does not require the signs of a finite word to be periodic.

We show that $A(X)$ has full column rank for **every $k$**, by evaluating at a root $\alpha$ of $X^2+X+1$ over $\mathbb F_4$. Full rank at one point proves that some $M$-row determinant is a nonzero Laurent polynomial. We give the second transfer proving the evaluated rank for unbounded $k$.

## Localizing the evaluated rows in the block index

Write $g=15$, $J=4k+1$, $K=2k$, and $L=Jg$. The two colors at the sample gap $g$ are determined by the original selector. For a color indicator $C$, all full blocks $0,\ldots,J-3$ have a $4$-periodic pattern in the block index, including the zero-residue bit. Only blocks $J-2,J-1,J$ differ at the upper end. The word is padded with zeros. Thus $\Gamma_C(z)=C(z)+C(z+4g)$ over $\mathbb F_2$ is supported in blocks
$$[-4,-1]\quad\hbox{or}\quad[J-6,J].$$

An original evaluated row comes from an actual lag $h=ag\pm r$, $r=3,4$, $1\le h\le L$. For each of its four lag classes (choice of sign and $r$), add to each row the row at $h+4g$, taking that row to be zero if above the last lag. This operation is invertible by descending back substitution. At a variable position $z=jg\pm r'$, $r-2\le r'\le r+2$, let $C$ be its occupied color. The resulting bit toggling this site, before multiplication by its power of $\alpha$, is
$$
\Gamma_C(z+h)+\Gamma_C(z+h+2)
+\Gamma_C(z-h-4g-2)+\Gamma_C(z-h-4g).
$$
Indeed expanding these four terms gives the neighbors for $h,h+2,h+4g,h+4g+2$, precisely the two successive differences of the original lag equations. All sums concern the same variable site. The color of a site is fixed while testing its neighbors.

Fold the block index $a$ to $q=\min(a,J-a)$ and the variable block index $j$ to $q'=\min(j,J-j)$. Both lie in $[0,K]$. At each $q'$ there are up to eight columns, given by the choice of $j=q'$ or $J-q'$, the sign of the radial displacement, and its parity. In each orientation of the coefficients above, $r'\le6$, $r\le4$, so every sub-block offset, including the added two, has magnitude strictly less than $g$. The possible nonzero values have one of the following properties:
- $j+a$ is within one of zero, or within seven of $J$;
- $j-a$ is within five of zero, or within five of $J$.

These overbounds follow by substituting the two block ranges for $\Gamma_C$, allowing the single block carry. In the first case use $|q'-q|\le |j-(J-a)|$ near $J$, and $|q'-q|\le j+a$ near zero. In the second case use $|q'-q|\le|j-a|$ near zero; near $J$, $j$ and $a$ are near opposite endpoints and $|q'-q|\le J-(j-a)$. In particular the conservative band $|q'-q|\le8$ covers every coefficient.

## Universal boundary and middle rows

For $k\ge16$ split the row levels into the first 16, the last 16 and the intervening levels. For a permitted offset $e=q'-q$ one has $|e|\le8$. Each of $j+a$ and $j-a$, when $a=q$ or $J-q$ and $j=q+e$ or $J-q-e$, is a signed copy of $e$ or $2q+e$, plus a multiple of $J$. All tests above concern distances from zero or $J$. The possibly relevant distances apart from the fixed $e$ are $2q+e$ and $J-2q-e$ or their distances from the other endpoint. In the middle, $q\ge16$ and $K-q\ge16$, so $2q+e\ge24$ and $J-2q-e\ge25$. The corresponding terms vanish whenever they require proximity to an endpoint. The remaining coefficients depend on $e$, the orientation/parity labels, and $q\bmod4$ through the site's color. Here $J\equiv1\pmod4$ at every $k$.

For a first-level $q<16$ with $k\ge16$, $J-2q-e\ge27$, so only $q$ itself and the fixed offsets matter. At the other end set $t=K-q$ for $0\le t<16$; then $J-2q-e=2t+1-e$ and $2q+e\ge26$. Only $t$ and $K\bmod4$ are needed. At both ends one also checks $0\le q'\le K$ and channel availability. The plus-side block indices are $0,\ldots,J-3$ and $J-1$ and the minus-side indices are $1,\ldots,J-2$ and $J$. These endpoint conditions obey the same split. This proves that, for all $k\ge16$, the first 16 layers are fixed, the middle has four templates repeated according to $q\bmod4$, and the final 16 have two versions according to $k\bmod2$. The verifier constructs them at $k=21,22$ and checks the full assembly independently against directly built band rows for $16\le k\le26$.

## Rank transfer and recurrence

At a layer append its rows to the live row basis over $\mathbb F_4$, pivoting on the least live column. Normalize each pivot to one, reduce the surviving rows by their other pivot columns, and discard the oldest block. The verifier requires **one pivot for every discarded active column**. This requirement ensures that existential projection cannot hide a nonzero vector in forgotten columns. At termination all remaining active columns are required to pivot. The resulting homogeneous system then has zero kernel. A direct non-banded rank calculation from the original radial equations checks $1\le k\le22$ and exercises an independent pivot order.

Once the first 16 layers are consumed, each subsequent forgotten block has all eight columns. The state before a middle layer consists of the canonical live matrix and $q\bmod4$. The first state repeats at $q=28$ after appearing at $q=16$. Every discarded active column has pivoted along that cycle. After any middle layer $q$ for which $q+16=2k$ one may append the appropriate final layers. The six possible terminations in one cycle correspond to $k=16,17,18,19,20,21$. All give 64 pivots for the 64 remaining columns. Adding 12 levels preserves both the state and the terminal parity and increases $k$ by six. This proves full rank for all $k\ge16$. [Exact evaluator and transfer](two_interval_operator.py)

To convert full rank into a sign bound, multiply the matrix by $X$, giving polynomial entries of degree at most two. Select any nonsingular $M$-row submatrix $B(X)$. Its determinant has degree at most $2M$ and its adjugate entries have degree at most $2M-2$. Multiply the shifted equations by the adjugate and by $1+X$ to remove the constant right-hand sides. On every sufficiently interior consecutive stretch each single sign-bit channel satisfies
$$ (1+X)\det B(X)\,x=0.$$
Factor out the lowest power of $X$. The remaining polynomial has degree $d\le2M+1$ and both endpoint coefficients one. If $d=0$, all the interior bits are zero. Otherwise its monic recurrence polynomial $G$ has unit constant coefficient, so $X$ is a unit of the finite ring $\mathbb F_2[X]/G$. Some $1\le p\le 2^d-1$ has $X^p=1$ in this ring. Thus any valid finite segment extends via the reversible recurrence to a bi-infinite sequence with period dividing $p$. This same $p$ works for all channels, giving the even physical sign lag $2p$. In the constant-polynomial case put $p=1$. In all cases $p\le B_0=2^{2M+1}$.

For an explicit conservative bound take $W=20M+4B_0+100$. In a width-$W$ window carrying the interior equations, take starting radii $4M+8$ and $4M+9$. In pairs of radii the original equations are available from pair index 2 through $\lfloor(W-4)/2\rfloor$. Shifting by $X$, applying the adjugate and one further shift, and removing the lowest monomial together cost at most $2M+2$ pair positions at either end. The chosen starts have at least this left margin, and their $p$ subsequent pair positions fit before the right margin. The same-channel signs at each start and $2p$ radii later therefore coincide. The distinct-edge positivity argument of the six-case proof applies verbatim and rules out all odd $y\ge4W+7$. Determinants or sharper recurrence periods can reduce this bound substantially. In particular $\log y=O(k)$ and hence $y\log y=O(m)$ for any such pair. For two-interval pairs of increasing length the relative gap $y/m$ tends to zero. The parameter $k$ itself remains unbounded.

Run `python3 two_interval_operator.py` from this directory to reproduce the [finite rank certificate](certificates/two-interval-operator.json). The theorem and computations in this note are external to Lean.
