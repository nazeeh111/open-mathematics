# Verifying succinct pallet layouts

Signed affine images of bounded polytopes of fixed dimension have a deterministic polynomial-time verifier for binary pallet loading. The verification uses two moments to certify that both the tile multiplicities and the covered-cell multiplicities are zero or one. A different succinct format, a directed acyclic graph of translated copies, has a coNP-complete disjointness test even when each of the two input graphs is itself a valid unit-tile packing.

## Signed polytope certificates

Fix a dimension bound $d$ independent of the input. A certificate is a list of terms. Term $i$ specifies an integer weight $c_i$, an orientation $\sigma_i$ with tile size $w_i\times h_i$, a rational polytope $P_i\subseteq\mathbb R^{d_i}$ with $d_i\le d$, and an integer affine map $F_i:\mathbb Z^{d_i}\to\mathbb Z^2$. The input supplies rational linear inequalities and explicit integer coordinate bounds for $P_i$. Every parameter point $u\in P_i\cap\mathbb Z^{d_i}$ contributes weight $c_i$ at anchor $F_i(u)$ with orientation $\sigma_i$. The verifier intersects the parameter domain with
$$
0\le (F_i(u))_x\le A-w_i,\qquad 0\le (F_i(u))_y\le B-h_i.
$$
We use $P_i$ below for this restricted polytope. Thus the semantics of the certificate retain only legal anchors.

For each orientation and legal anchor $p$, let $m_{\sigma,p}$ be the total integer weight there. Its first moment is
$$
M=\sum_i c_i\,|P_i\cap\mathbb Z^{d_i}|.
$$
To compute $S=\sum_{\sigma,p}m_{\sigma,p}^2$, sum over **ordered** term pairs $i,j$ of the same orientation. Count integral points $(u,v)$ in $P_i\times P_j$ satisfying $F_i(u)=F_j(v)$, with weight $c_i c_j$. This includes $i=j$ and counts pairs of distinct parameter points that map to the same anchor. The verifier requires $M\ge n$ and $S=M$. Each integer $c$ satisfies $c(c-1)\ge 0$, with equality exactly for $c\in\{0,1\}$. It follows that every $m_{\sigma,p}$ is zero or one.

Let $b_z$ count the resulting tiles covering the open unit cell at lattice anchor $z$. Because placements are integral, disjoint interiors are equivalent to $b_z\le1$ for every cell. The first moment is $abM$. To compute $T=\sum_z b_z^2$, count lattice points $(u,v,r,s)$ satisfying
$$
\begin{gathered}
u\in P_i,\quad v\in P_j,\qquad
0\le r_x<w_i,\quad 0\le r_y<h_i,\quad
0\le s_x<w_j,\quad 0\le s_y<h_j,\\
F_i(u)+r=F_j(v)+s.
\end{gathered}
$$
Use all ordered term pairs and again weight each count by $c_i c_j$. Expanding the square of each cell's signed contribution gives this formula. The verifier requires $T=abM$, so the same integer identity forces all $b_z$ to be zero or one. An accepted witness gives an integer packing. Conversely every list of terms whose net weights describe an integer packing of at least $n$ tiles passes.

The verifier calls fixed-dimensional lattice-point counting on a quadratic number of bounded polytopes, each of dimension at most $2d+4$. The affine constraints have polynomial bit length in the input and the certificate. Each count is bounded by the number of points in the product of the supplied coordinate boxes and the two in-tile offset boxes, so counts, weighted sums, and comparisons also have polynomial bit length. Barvinok's fixed-dimensional counting theorem makes the entire check polynomial in the combined length of the input and witness. [Barvinok, 1994](https://doi.org/10.1287/moor.19.4.769)

### Short rational generating functions

The verifier also handles bounded-index rational generating functions with integer numerator coefficients. For each orientation, suppose the generating function is given as a sum of terms
$$
\frac{c_i X^{q_i}}{\prod_{j=1}^{k_i}(1-X^{v_{ij}})},\qquad
k_i\le d,\quad q_i,v_{ij}\in\mathbb Z^2,\quad v_{ij}\ne0,\quad c_i\in\mathbb Z,
$$
where $X^{(p_1,p_2)}=x^{p_1}y^{p_2}$. Choose a vector $\ell=(1,t)$ of integer coordinates with $\ell\cdot v_{ij}\ne0$ for all denominator vectors. With $D$ denominator vectors in the description, testing $t=0,\ldots,D$ suffices because each factor forbids at most one choice. Rewrite each factor with negative dot product by
$$
\frac{1}{1-X^v}=\frac{-X^{-v}}{1-X^{-v}}.
$$
After absorbing the sign and monomial into the numerator, every $v_{ij}$ has positive dot product with $\ell$. Expand in nonnegative powers of these monomials. This gives the signed polytope term with parameters $e_j\ge0$, map $F_i(e)=q_i+\sum_j e_jv_{ij}$, and the legal anchor constraints. To obtain explicit coordinate bounds for $e$, let $U$ be the maximum of $\ell\cdot z$ over the legal anchor box. Since each $\ell\cdot v_{ij}\ge1$, every legal parameter tuple has $0\le e_j\le U-\ell\cdot q_i$. An empty box or a negative upper bound gives an empty term.

This construction keeps all coefficient calculations integral. In particular, if the rational function equals the finite indicator polynomial of a placement set, expanding it in the common direction and restricting its anchors preserves that indicator. Bounded-index functions of this form therefore offer an alternative syntax for checkable candidate layouts. The [separated-vacancy family](separated-vacancies.md) already has witnesses even in the affine-box specialization. Its copy displacement at level $j$ is $2^j(W_0-b,H_0+a)$. At any fixed level the offsets due to higher copy choices form one arithmetic progression. A local grid needs two indices, and its occurrences add one progression index. This gives $O(1+\log K)$ terms of dimension at most three for $K$ vacancies.

## Two translated-copy layouts can be hard to compare

A translated-copy DAG has a leaf at $(0,0)$. At an internal node the layout is the union of the child layouts after applying the edge translations. For unit tiles with integer anchors, overlap between two layouts is equivalent to sharing an anchor. The disjointness decision is in coNP. A witness to overlap chooses one root-to-leaf path in each DAG. Summing the edge labels along each path gives the shared anchor, with polynomially many bits.

For coNP-hardness reduce the complement of SUBSET SUM, with positive binary weights $w_0,\ldots,w_{m-1}$ and nonnegative binary target $t$. Define
$$
X_0=Y_0=\{(0,0)\},\qquad
X_{i+1}=X_i\cup\bigl(X_i+(w_i,2^i)\bigr),\qquad
Y_{i+1}=Y_i\cup\bigl(Y_i+(0,2^i)\bigr).
$$
Compare $X_m$ with $Y_m+(t,0)$. Both descriptions have $O(m)$ nodes, and their edge labels have polynomial total bit length. At stage $i+1$, the two child copies start in disjoint vertical ranges, $0\le y<2^i$ and $2^i\le y<2^{i+1}$. Thus each graph is a valid unit-tile layout, even under a local test that requires the child bounding boxes to have disjoint interiors. Both layouts lie inside a common pallet of width $1+\max(t,\sum_i w_i)$ and height $2^m$.

The anchors in $X_m$ are exactly
$$
\left(\sum_{i\in I}w_i,\ \sum_{i\in I}2^i\right),
\qquad I\subseteq\{0,\ldots,m-1\}.
$$
The anchors in the second layout are $(t,y)$ for every integer $0\le y<2^m$. They share an anchor exactly when a subset sums to $t$. This proves coNP-completeness, including on the stated restriction. [Karp, 1972](https://www2.seas.gwu.edu/~simhaweb/champalg/tsp/papers/KarpOriginal.pdf)

Globally testing a merge of two succinct layouts can therefore be hard even when every merge inside either child has a local geometric proof. A polynomial-time general conversion of these DAG layouts into the signed polytope format at any fixed dimension would imply $\mathrm P=\mathrm{NP}$. After conversion, the signed sum of lattice-point counts across pairs of terms from the two layouts gives the number of shared anchors. This consequence concerns efficient conversion of arbitrary supplied layouts.

### A conditional size barrier for arbitrary layouts

There is also a barrier to representing *every* valid translated-copy DAG by polynomially many signed polytope terms, even if the conversion is allowed unbounded time. Suppose a fixed dimension $d$ and a fixed polynomial bound the size of such a representation for every valid DAG layout in terms of its description size. Then $\mathrm{NP}\subseteq\mathrm{P/poly}$.

For each $m$, construct a single DAG $U_m$ that covers all lists of $m$ weights of $m$ bits each. Let $W$ be the integer that encodes the concatenation of the weight bits $b_{ij}$, ordered so bit $j$ of weight $i$ has place value $2^{im+j}$. Choose a subset using flags $s_i\in\{0,1\}$ and let $S=\sum_i s_i2^i$ be its mask. The intended anchors are
$$
\left(\sum_{i,j}s_i b_{ij}2^j,\quad 2^m W+S\right).
$$
A path through the DAG first chooses $s_i$ at item $i$, adding $s_i2^i$ to the vertical coordinate. It then traverses one of two chains, according to $s_i$. At step $j$ of a chain it chooses $b_{ij}\in\{0,1\}$ and adds the translation $(s_i b_{ij}2^j,\ b_{ij}2^{m+im+j})$. The two chains merge at the next item. Parallel edges can be replaced by a pair of intermediate nodes if needed. This uses $O(m^2)$ nodes and polynomially many bits. The vertical coordinate uniquely determines the weight bits and subset flags, so every pair of distinct paths produces disjoint unit tiles. The layout lies in the pallet of width $1+m(2^m-1)$ and height $2^{m^2+m}$.

For a particular input weight list with code $W$ and target $t$, query the vertical interval at $x=t$ with $2^mW\le y<2^m(W+1)$. It meets $U_m$ exactly when that input has a subset with sum $t$. A signed polytope representation of $U_m$ answers the query by adding the three interval constraints to each affine map and summing the weighted lattice-point counts in dimension at most $d$. Store one assumed polynomial-size representation as advice for each input length, padding the weight list and bit widths with zeros to fit $m$ equal to the input length. The resulting polynomial-time algorithm with polynomial advice decides SUBSET SUM, which gives $\mathrm{NP}\subseteq\mathrm{P/poly}$ by NP-completeness. This argument concerns the size of representations of prescribed layouts, including ones that may be far from optimal.

For the original five-integer problem, the signed polytope verifier would give NP membership if every YES instance had a polynomial-length witness at one fixed dimension. That representation theorem remains open. The DAG reduction uses the layouts as part of the input. Its unit-tile pallets have trivial packing optima.
