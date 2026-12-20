# Off-diagonal books sharing a triangle

**Resolved by Lulu Dai, Chunchao Fan and Qizhong Lin.** Their [Theorem 1.1, p. 3](https://arxiv.org/pdf/2612.18277#page=3) gives

$$
r\bigl(B_{\lfloor cn\rfloor}^{(3)}, B_n^{(3)}\bigr)=3n+o(n),
\qquad c=(\sqrt[3]{3}-1)^3.
$$

This is a verification of the [11 December 2026 preprint, version 1](https://arxiv.org/abs/2612.18277v1). The asymptotic result is due to the authors. The checks below concern the specified endpoint and rounding.

## Which theorem applies

A book has a clique of size $r$ as its spine and $m$ further distinct vertices adjacent to the entire spine. Edges between pages are unrestricted. Write $R_n$ for the number above, with red first. [Conlon, Fox and Wigderson, Section 6](https://arxiv.org/pdf/2110.14483#page=33) raised the crossover question. The [October paper by Dai, Fan and Lin](https://arxiv.org/abs/2610.38515) treats triangles sharing an edge, where $r=2$.

The December theorem covers every fixed $r\ge3$ and $0<\alpha\le1$. For $\lceil\alpha n\rceil$ red pages and $n$ blue pages its leading coefficient is $\max\{r,(1+\alpha^{1/r})^r\}$. At $r=3$ and $\alpha=c$ both terms are exactly $3$. Deleting surplus red pages preserves a copy, so

$$
R_n\le r\bigl(B_{\lceil cn\rceil}^{(3)},B_n^{(3)}\bigr)=(3+o(1))n.
$$

For the reverse bound take three parts of size $n+2$. Colour across parts red and within parts blue. Every red triangle meets all parts and has no red page. Every blue triangle lies in one part and has exactly $n-1$ blue pages. Hence $R_n\ge3(n+2)+1=3n+7$ once $\lfloor cn\rfloor\ge1$. This proves the limit. The finite lower bound alone does not establish exact equality.

## Check of the upper bound at the endpoint

Here is the specialization of [Sections 2 and 3](https://arxiv.org/html/2612.18277v1) to triangles. Put $p=3^{-1/3}$ and $q=1-p$. Then $p^3=1/3$ and $q^3=c/3$. For $\zeta>0$ take $N=\lceil(3+\zeta)n\rceil$. Write $b_R,b_B$ for the maximum numbers of pages on red and blue spines divided by $N$, using zero if there is no spine of that colour. Avoiding both books even with the red ceiling implies

$$
b_R\le q^3-\Delta,\qquad b_B\le p^3-\Delta,
\qquad \Delta=\frac{q^3\zeta}{3+\zeta}>0.
$$

**The scalar step.** Theorem 2.1 is needed at both $s=p$ and $s=q$. Write $h=1-s$, $C=(h/s)^2$. For four numbers $u_i\in[0,1]$ it gives

$$
F(u)=\sum_i(1-u_i)^3+C\sum_j\prod_{i\ne j}u_i\ \ge\ 4h^2.
$$

To check this directly, at a minimum any two free coordinates $a\ne b$ in $(0,1)$ would have mixed second derivative $3(2-a-b)$ by subtracting the two stationarity equations. The Hessian minor is then $36(1-a)(1-b)-9(2-a-b)^2=-9(a-b)^2<0$, impossible. The diagonal point $u_i=s$ gives $4h^2\le4p^2<2$, excluding two zero coordinates. At a coordinate equal to one the derivative is positive since at least two other coordinates are positive.

With just one zero the remaining three coordinates must therefore be equal to some $v\in(0,1)$. Stationarity gives $Cv^2=3(1-v)^2$, so $v=\sqrt3\,s/(h+\sqrt3\,s)$. The inward derivative at the zero is $3(Cv^2-1)<0$. Indeed $h\le p$ and $1/p+1/\sqrt3>10/7+4/7=2$ imply $\sqrt3\,h<h+\sqrt3\,s$. This excludes the last face. At an interior minimum all coordinates agree, and stationarity gives $u_i=s$.

**Arbitrary colourings.** Apply the [equitable partition lemma of Conlon, Fox and Wigderson](https://arxiv.org/pdf/2001.00407#page=5) to the red graph. For the [extension estimate, Corollary 2.6](https://arxiv.org/pdf/2001.00407#page=7), fix a colour and three sets $U_1,U_2,U_3$. Require every pair $(U_i,U_j)$ with $i<j$ to be $\varepsilon$-regular in that colour, including a self-pair whenever sets coincide. If the product of the three pair densities is at least $\lambda$ and $0<\varepsilon\le\lambda^3/9$, some triangle with its vertices in the specified sets has at least

$$
\sum_v \prod_{i=1}^3 d(v,U_i)-4\lambda N
$$

pages in that colour. Here $d(v,U)$ is the fraction of $U$ adjacent to $v$ in that colour. Internal regularity transfers to the second colour with a vanishing error from the missing loops. Indeed, for subsets $X,Y$ of a cluster, the two densities sum to $1-|X\cap Y|/(|X||Y|)$.

Classify each cluster by its internal majority colour, breaking ties arbitrarily. Its density in that colour is at least $1/3$ for large $n$. On the red class join regular pairs with blue density at least $\gamma$. A four-clique would give four internal red triangle estimates and four blue estimates, one across each choice of three clusters. For each vertex $v$ put $u_i=1-d_R(v,V_i)$. Replacing $d_B(v,V_i)$ by $u_i$ costs at most three in each summed product since a loop is missing only in the vertex's own cluster. Weight the blue estimates by $C=(q/p)^2$, add, and divide by $4N$. The scalar bound at $s=p$ gives

$$
b_R+Cb_B\ge q^2-4\lambda(1+C)-3C/N.
$$

This contradicts the gap above since $q^3+Cp^3=q^2$. The same argument at $s=q$ excludes a four-clique on the blue class with red cross-pairs.

Let $a$ be the fraction of red clusters and $d$ the mean red density between the two classes. Within a class of size $m$, Turán gives at least $m^2/6-m/2$ unordered nonedges. Apart from irregular pairs, these have majority-colour density above $1-\gamma$. Average the internal triangle estimates over each class, count these pairs twice and use convexity of the cube on all cross-class densities. For $k$ clusters this gives

$$
b_R\ge a/3+(1-a)d^3-\xi,\qquad
b_B\ge(1-a)/3+a(1-d)^3-\xi,
$$

where $\xi=1/k+\varepsilon+3\gamma+4\lambda+o(1)$. Each cluster has at most $\varepsilon k$ irregular partners, so the error is uniform even for a small class. Choose $3\gamma<\Delta/8$, then $\lambda<\min\{\gamma^3,1/27,\Delta/32\}$, then $\varepsilon<\min\{\lambda^3/9,\Delta/8\}$. Use partition parameter $\varepsilon/2$ and minimum cluster count greater than $8/\Delta$. The count is bounded independently of $n$, so $\xi<\Delta$ for large $n$.

If $d\ge q$, the red bound contradicts the gap. Otherwise $1-d>p$ and the blue bound contradicts it. With just one class its bound is $1/3-\xi$ or better. Thus the upper bound applies to every colouring.

## Random and weighted constructions

On $M=\lfloor3n-n^{2/3}\rfloor$ vertices colour edges independently with blue probability $p$. For a fixed triple the two common-neighbour counts have marginal laws $\mathrm{Bin}(M-3,1/3)$ and $\mathrm{Bin}(M-3,c/3)$, independent of the triple's internal edges. The gaps from the blue and red targets are at least $n^{2/3}/3$ and $cn^{2/3}/3-1$, respectively. Both exceed $cn^{2/3}/6$ for large $n$. Hoeffding's inequality and a union bound give failure probability at most

$$
2\binom M3\exp(-c^2 n^{1/3}/54)=o(1).
$$

This checks simultaneous avoidance without assuming independence between triples.

In particular no fixed weighted block model can give a strict improvement. Use positive weights $w_i$ summing to one and independent edges with symmetric probabilities $P_{ij}$ in a given colour, including the diagonal. For every triple of indices $i,j,k$, with repeats allowed, feasibility means $P_{ij}P_{ik}P_{jk}>0$. Its expected page fraction up to rounding is

$$
\sum_\ell w_\ell P_{i\ell}P_{j\ell}P_{k\ell}.
$$

Use the complementary matrix for the other colour. If all feasible red fractions were strictly below $c/3$ and all feasible blue fractions strictly below $1/3$, finiteness would leave a common positive gap. It would persist with thresholds $c/(3+\eta)$ and $1/(3+\eta)$ for some $\eta>0$. On $\lfloor(3+\eta)n\rfloor$ vertices, rounding block sizes to within one and removing the spine change expectations by only $O(1)$. Independent page indicators for each fixed triple then give a union bound of order $n^3\exp(-\Omega(n))$, contradicting the theorem.

## Lean verification scope

[Crossover.lean](Crossover.lean) checks the tripartite obstruction, page deletion and the two bounds for the floor. [Check.lean](Check.lean) derives the epsilon definition of $R_n/n\to3$ for $x>0$, $x^3=3$ and $c=(x-1)^3$. It takes the defining Ramsey threshold property and the upper half of Theorem 1.1 for spine size three as explicit hypotheses. The regularity argument and probability estimates above are written checks.

The check used Lean 4.19.0 and [Mathlib v4.19.0](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). The four axiom reports list only standard Lean foundations (`propext`, `Classical.choice` and `Quot.sound`, or a subset). To replay, enter a shell with this Mathlib available via `lake env bash`, set `src` to the absolute path of this directory, then run

```sh
set -e
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
lean -DwarningAsError=true -R "$src" -o "$out/Crossover.olean" "$src/Crossover.lean"
lean -DwarningAsError=true -R "$src" -o "$out/Check.olean" "$src/Check.lean"
```
