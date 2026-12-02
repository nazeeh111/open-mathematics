# A perimeter obstruction for Voronoi pullbacks

Let $B_n$ be invertible real matrices with $|\det B_n|=1$ and $\|B_n\|_{2\to2}\to1$. Write $P=\mathrm{Vor}(B_n\mathbb Z^n)$ for the ordinary Euclidean Voronoi cell at zero, and $K=B_n^{-1}P$. Then
$$
\frac{\mathcal H^{n-1}(\partial K)}{\sqrt n}\longrightarrow\infty.
$$
In particular, taking the operator norm of the forward basis matrix towards one cannot recover the sharp constant by this construction. This hypothesis permits very small singular values.

**Cube coordinates.** Suppress $n$ and write $b_i=Be_i$, $s_i=\|b_i\|_2$, $M=\|B\|_{2\to2}\ge1$. Nearest-center inequalities for the neighbors $\pm b_i$ put
$$
 z_i=\langle Bx,b_i\rangle/s_i^2\in[-1/2,1/2]\qquad(x\in K).
$$
The full coordinate map has matrix $G=\operatorname{diag}(s_i^{-2})B^tB$. Since $K$ tiles by integer translations, it has volume one. For $X$ uniform on $K$, change of variables gives the density of $GX$ as $\prod_i s_i^2$ on $GK$ and zero elsewhere. This density is bounded by $M^{2n}=\exp(o(n))$ relative to the uniform probability on the cube. The same bound holds on any coordinate marginal. All volumes and perimeters below are measured in the original $x$ coordinates.

**Usable directions.** Take $I=\{i:s_i\ge1/2\}$ and $d=|I|$. Hadamard gives $1\le\prod_i s_i\le 2^{-(n-d)}M^d$, so $d/n\to1$. The principal block $H=G_{I,I}$ has unit diagonal and operator norm at most $4M^2$, by the factorization of $G$. No symmetry of $H$ is needed.

**Boundary layers.** Fix $0<\varepsilon<1/4$. Let $N$ count $i\in I$ for which $|z_i|>1/2-\varepsilon$. Under uniform cube measure this count is binomial with mean $2\varepsilon d$. The multiplicative Chernoff bound gives probability at most $\exp(-\varepsilon d/4)$ for $N<\varepsilon d$. Under the law of $GX$ the same event thus has probability at most $M^{2n}\exp(-\varepsilon d/4)=o(1)$.

**Flux.** Put $a=\varepsilon d$ and use the clipped ramp
$$
 f(t)=\operatorname{sgn}(t)\min\{1,(|t|-1/2+\varepsilon)_+/\varepsilon\}.
$$
Write $u=(f(z_i))_{i\in I}$, $D=(a+\|u\|_2^2)^{1/2}$. Use the vector field $F$ whose $I$-coordinates are $u/D$ and whose remaining coordinates vanish. Its Euclidean norm is at most one. Almost everywhere in $K$, the ramp has slope $1/\varepsilon$ on the counted coordinates and vanishes on the others. In particular $f'(z_i)u_i=u_i/\varepsilon$. The chain rule, using $H_{ii}=1$, gives
$$
 \mathrm{div}\,F=\frac{N}{\varepsilon D}-\frac{u^tHu}{\varepsilon D^3}
 \ \ge\ \left(1-\frac{4M^2}{a}\right)\frac{N}{\varepsilon D}.
$$
Here $\|u\|_2^2\le N$ and $D^2\ge a$. For sufficiently large $n$ this is nonnegative. On $N\ge a$, monotonicity of $t/\sqrt{a+t}$ yields $N/D\ge\sqrt{a/2}$. The divergence theorem applies to the globally Lipschitz field on the bounded polytope $K$ (equivalently, mollify the field before integration). Since $|K|=1$ and $\|F\|\le1$,
$$
 \liminf_{n\to\infty}\frac{\mathcal H^{n-1}(\partial K)}{\sqrt n}
 \ \ge\ \frac1{\sqrt{2\varepsilon}} .
$$
Taking arbitrarily small fixed $\varepsilon$ proves the assertion.

**Other basis matrices.** This argument only excludes the stated regime. For example the scale in the explicit shear of Novaga–Song §4 grows like $\sqrt{\log n}$, and the cube-density estimate above then gives no concentration at fixed layer thickness. Moreover, the existence question ranges over all convex integer tiles, with no Voronoi representation assumed. [Novaga–Song, §4 and Question 16](https://arxiv.org/html/2611.34898v1#S4)
