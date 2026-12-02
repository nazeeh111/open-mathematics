# Signed endpoint blocks for two agreement intervals

Use the notation of the [two-interval parity classification](two-intervals.md). Set $m=4ky+1$ with $k\ge1$, odd $y>1$, $x=m-y$, and $L=m+y-1=(4k+1)y$. For each occupied site $i$ put $p_i\in\{\pm1\}$ for the coefficient in its unique signed sparse row, either the row on $S\cap T$ or the one on $S\setminus T$. Call that choice the color of the site. An ordinary positive-lag equation adds the products on pairs of sites of the same color. These signs belong to the second signed split in the two-selector proof.

**Endpoint theorem.** For every actual binary Golay pair with this support, there is one sign $\epsilon$ such that
$$p_{L-j}=\epsilon(-1)^jp_j\quad (0\le j<y),\qquad p_{x-1}=\epsilon p_{2y}.$$
This applies for arbitrary $k$, including even $k$.

Write $P(z)=\sum_{i=0}^{y-1}p_i z^i$ and $R(z)=\sum_{j=0}^{y-1}p_{L-j}z^j$. Up to exchanging the two colors, the site $i$ has color $1+i\pmod2$ for $0\le i<y$, and the site $L-j$ has color $j\pmod2$ for $0\le j<y$. The latter formula follows by reflecting the first-half index $(4k-1)y+1+j$, including the endpoint $j=y-1$ at $4ky$. For $i=y+t$ with $0\le t<y$ the color is $1+t\pmod2$, equal to $i\pmod2$.

At lag $L-h$ for odd $1\le h<2y$, there are no internal edges of the first run (span $x-1=L-2y$), or of the shorter final run. A cross edge has indices $i,L-j$ with $i+j=h$ and $0\le j<y$. The sites of the first block $0\le i<y$ match colors, whereas those with $y\le i<2y$ have opposite colors. The lag sum is therefore exactly the coefficient of $z^h$ in $PR$. All odd coefficients of this product vanish.

Write $P=A(z^2)+zB(z^2)$ and $R=C(z^2)+zD(z^2)$. Then $AD+BC=0$. Put $h_0=(y-1)/2$. The reductions of $A,B$ modulo two are $J_{h_0+1},J_{h_0}$, where $J_h=1+z+\cdots+z^{h-1}$. These are coprime: $J_{h_0+1}-zJ_{h_0}=1$. Their leading coefficients are units over the integers, so a positive-degree common monic divisor in $\mathbb Q[z]$ would yield a positive-degree common divisor modulo two by Gauss's lemma. Hence $A\mid C$; both have degree $h_0$ with leading coefficient a sign. Likewise $D=-\epsilon B$ where $C=\epsilon A$. This proves $R(z)=\epsilon P(-z)$.

For the final relation choose any odd $1\le t<y$ and consider lag $L-2y-t$. Its edges inside the first run have the form $(i,x-1-j)$ with $i+j=t$. The color at $x-1$ is zero, and for $1\le j<y$ the color at $x-1-j$ is $1+j\pmod2$. Thus just $j=0$ matches. The cross edges have $i+j=2y+t$, $0\le j<y$. Those with $i$ in the second block $[y,2y)$ have opposite colors. In the third block $i=2y+a$ the color is $a\pmod2$ for $a>0$, with the exceptional color one at $a=0$; here $j=t-a$. Thus just $i=2y$ matches. For $k=1$ and $t=y-2$ this lag is still at least two more than the final run's span, and it only increases with $k$. The full signed equation is
$$ p_t p_{x-1}+p_{2y}p_{L-t}=0. $$
Substitution of the endpoint theorem at the odd index $t$ gives the claimed relation.

The classical gap-number-one theorem of Eliahou, Kervaire and Saffari, Theorem 4.8 of *On Golay polynomial pairs*, treats $y=1$. In the two-interval shape the gap number counts the $y$ omitted sites between the runs of the common-support rows. The endpoint theorem above leaves the remaining sign equations open for general $k,y$. [Jedwab and Parker, §5](https://www.ii.uib.no/~matthew/GolayBarker.pdf)
