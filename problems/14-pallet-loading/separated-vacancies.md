# How many rectangles must a pallet certificate describe?

**Theorem.** There are YES instances of binary input length $L$ for which every optimal packing requires $2^{\Omega(L)}$ entries in either of two explicit lists: a partition of the unused area into rectangles, or a list of rectangular blocks filled by homogeneous grids of tiles. This holds even when the listed rectangles have real coordinates. The same instances have polynomial-size certificates that reuse subpackings. The lower bound concerns the two list formats; it leaves general NP membership open.

Here a homogeneous grid block is a fully tiled rectangle with one orientation and whole rows and columns. A reference to a repeated block with a multiplicity or with a rule for its locations is already a different representation. Throughout, rectangles can meet on edges. Statements about partitions and waste disregard shared edges.

## A residue constraint on every integer packing

Fix one of the tile sides $m\in\{a,b\}$. Count unit cells by their lower-left coordinates modulo $m$ in each axis. Let $u_i$ and $v_j$ count pallet columns and rows of residue $i,j$. Write $w_{ij}$ for the number of uncovered cells in residue pair $(i,j)$. In a tile whose width is $m$, each occupied row contains every horizontal residue exactly once. Its contribution to the residue table depends only on $j$. For height $m$, the contribution depends only on $i$. Summing over all tiles gives integer vectors $s,t$ with

$$w_{ij}=u_i v_j-s_i-t_j.$$

If total waste is $K<m$, some residue row $i_0$ and some residue column $j_0$ in the waste table are empty. Subtracting that row and column and adding back their intersection cancels $s,t$ and gives

$$w_{ij}=(u_i-u_{i_0})(v_j-v_{j_0}).$$

For a pallet width with remainder $r$ modulo $m$, the first $r$ horizontal residues have the high count and the others have the low count, one smaller. The same holds vertically with remainder $s$. Suppose $0<r,s<m$. Opposite high/low choices for the two empty indices give a negative table entry, which is impossible. If both empty indices are low, the table consists of ones on the $r\times s$ product of high classes. If both are high, the ones occur on the $(m-r)\times(m-s)$ product of low classes. The cardinality of the chosen product must equal $K$.

## A family with many compulsory, separated vacancies

Fix $t\ge 0$, $K=2^t$, $a=K+2$, $b=K+3$, and $D=ab$. Begin with the $(2D+1)$-square. Four rectangles around its central unit cell form a pinwheel. Their sizes alternate between $(D+1)\times D$ and $D\times(D+1)$. Each is tiled by two grids because $D$ is divisible by both $a,b$, and $D+1=a^2+b$. For example, split the first arm into widths $a^2$ and $b$ and use tiles of widths $a$ and $b$, respectively.

Now suppose a packing of a $W\times H$ pallet has $j$ vacancies, with

$$W\equiv1,\ H\equiv j\pmod a,\qquad W\equiv j,\ H\equiv1\pmod b.$$

All four congruences hold at the seed with $j=1$. Put two copies of this packing in a pallet of size $(2W-b)\times(2H+a)$. For clarity the entire partition is given below.

| Part | Lower left | Size |
| --- | --- | --- |
| First copy | $(0,0)$ | $W\times H$ |
| Right grid | $(W,0)$ | $(W-b)\times(H+a)$ |
| Second copy | $(W-b,H+a)$ | $W\times H$ |
| Left grid | $(0,H)$ | $(W-b)\times(H+a)$ |
| Center tile | $(W-b,H)$ | $b\times a$ |

The five rectangles have disjoint interiors and fill the new pallet. The two grids use width $a$ and height $b$, since $b=a+1$, $W-b\equiv0\pmod a$, and $H+a\equiv0\pmod b$. The new dimensions satisfy the four congruences with $2j$ in place of $j$. Iterate $t$ times. The final sizes and requested count are

$$A=b+K(2D+1-b),\qquad B=K(2D+1+a)-a,\qquad n=(AB-K)/D.$$

The construction fits $n$ tiles. Since $K<D$, one more tile would exceed the pallet area. In particular every packing meeting the threshold is optimal and leaves exactly $K$ area unused. Each dimension is $O(K^3)$ and $n=O(K^4)$, so the five-number bit length is $\Theta(1+\log K)$.

Apply the residue constraint with $m=a$. The high classes form a $1\times K$ rectangle, and the low classes contain $(a-1)(a-K)>K$ pairs. Thus every vacancy has $x\equiv0\pmod a$ and the $K$ vertical residues are all distinct. Modulo $b$, the only possible product is the $K\times1$ high rectangle, so every vacancy has $y\equiv0\pmod b$ and all horizontal residues are distinct. In any integral optimal packing two different vacancies therefore differ by at least $a$ in horizontal coordinate **and** at least $b$ in vertical coordinate.

## Real placements and explicit descriptions

If an integer packing's waste is partitioned into nonempty integer rectangles, each such rectangle contains at most one vacancy. For a real packing with $q$ rectangular waste pieces, form the sorted lists of every tile and waste-piece endpoint on each axis, including the pallet endpoints. These lines partition the pallet into elementary rectangles. Floor the coordinates in both lists. The lists remain ordered and the surviving elementary rectangles still partition the pallet; zero-width or zero-height strips disappear. Each original rectangle maps to one rectangle or collapses, because its rows and columns are consecutive in the lists. Each tile retains its integral side lengths. This gives an integer packing and at most $q$ integer rectangles covering its waste. Therefore $q\ge K$.

For a packing supplied as $p$ homogeneous grid blocks, flooring just the block coordinates preserves their integral dimensions and the separation inequalities. Retile each rounded block with its original grid. On a horizontal line through the middle of any missing cell, both endpoints of the cell's open interval are block edges or pallet edges, since every other vacancy has a different row. Altogether those endpoints give $2K$ different horizontal coordinates: distinct vacant columns differ by at least $a$. At most two coordinates can be pallet edges, and each block supplies at most two more. Thus $p\ge K-1$. This argument covers grid blocks at arbitrary real offsets. We do not assert any bound on the number of connected components of waste before rounding.

### Changing to equivalent dimensions cannot remove the block obstruction

Suppose a second instance preserves every comparison $ia+jb\le D$ for $i,j\ge0$, $i+j\le n$ and $D\in\{A,B\}$, using its corresponding dimensions on the other side. Consider a homogeneous-block placement of exactly $n$ tiles in that instance. Keep the orientation, number of rows and number of columns of each occupied block. Choose one separating axis and direction for every pair of blocks. As in the [normalization proof](normalization.md), this gives two acyclic graphs. On each axis a directed path's required length is a sum of tile sides: a block contributes its number of columns or rows times one side length. Each contribution uses at most as many summands as the number of tiles in that block. The entire path uses at most $n$ summands, so its fit transfers back to the original pallet. Longest-path coordinates give disjoint placements of the very same grid blocks with the original tile sides.

Consequently the minimum number of flat homogeneous blocks for **exactly** $n$ tiles is invariant under every such change of dimensions. If a certificate instead exhibits more than $n$ tiles, keep full blocks until the target is reached and retain a prefix of the final grid in row order. The partial grid splits into at most two rectangular grids. This costs at most one extra block. Thus searching equivalent aspect ratios before emitting a flat list still faces the exponential lower bound.

## What a shorter certificate uses

The verifier stores the seed grids and the five-child partition at each subsequent level, pointing to the same earlier packing twice. At a grid it checks orientations and divisibility. At an internal node it checks integer containment, pairwise separation, equality of the child areas' sum to the parent area, and the sum of tile counts. Topological order prevents cycles. These checks prove feasibility by induction without expanding the copies. On this family there are $O(\log K)$ distinct nodes with $O(\log K)$-bit coordinates and counts, for $O(\log^2 K)$ bits in a direct encoding. The construction even places its holes along one arithmetic progression: each recursive displacement $(W-b,H+a)$ doubles at the next level.

This identifies two different missing theorems in a recursive approach to the original question. An allowed class of cuts has to attain every optimum. Then some attaining derivation has to have polynomially many distinct subproblems, or another polynomial-size verification method. Birgin, Lobato and Morabito conjectured optimality for their combined recursive five-block and L-shaped partition algorithm. Their tabulation sizes depend on numerical raster sets. Our lower bound applies to explicit blocks and is compatible with that conjecture. [An effective recursive partitioning approach](https://users.ime.usp.br/~egbirgin/publications/blm.pdf)

The proof uses residue counting related to classical bar-packing bounds. Barnes's asymptotic theorem gives exact waste for sufficiently large pallets with a fixed coprime tile shape. The dimensions above are explicit for varying tile shapes, and their attainability follows from the displayed construction. We make no claim of priority for the construction or lower bound. [Barnes](https://doi.org/10.1016/0012-365X(79)90115-8) · [Letchford and Amaral](https://doi.org/10.1016/S0377-2217(00)00163-6)

## Can both residue tables certify a packing?

They can both pass on a NO instance. For any $j\ge1$, ask for $14j+1$ tiles of size $3\times4$ in a $14\times(12j+1)$ pallet. This would leave two cells. For example, $(5,4)$ and $(8,8)$ pass both modulus tests already at $j=1$. The exact optimum is $14j$: tile each $14\times12$ strip using widths $3,3,4,4$. Here is why one additional tile is impossible.

First, the outermost row and column on every side must be full. A maximal run of boundary vacancies would have width at most two. At its ends are tiles or the pallet wall. Those end tiles extend at least three cells inward. Across the first three layers no tile can enter the gap from either end, and a tile cannot fit entirely within its width. This would leave at least three vacancies. The tiles incident on each full edge cover at least three layers there.

Write $P_y$ for the number of width-four, height-three tiles in row $y$, and $Q_y$ for the other orientation. Every full row has $(P_y,Q_y)=(2,2)$, the unique nonnegative solution of $4P+3Q=14$. If $S_y$ counts width-four tiles starting in row $y$, then

$$S_y=S_{y-3}+P_y-P_{y-1},$$

with zero values before the board. The analogous start count for width-three tiles uses lag four and $Q$. Along an initial sequence of full rows these start counts are two at multiples of their respective lags and zero elsewhere.

Modulo 4 the vacancies must occupy the high product $\{0,1\}\times\{0\}$. Modulo 3 there are two options.

- For the low product $\{2\}\times\{1,2\}$, the two affected rows are different. Their first row $y$ is not a multiple of three and has exactly one vacancy. Its width equation is $4P_y+3Q_y=13$, forcing $P_y=1$. The lag-three formula then gives $S_y=-1$.
- For the high product $\{0,1\}\times\{0\}$, each affected row is a multiple of 12. Let $y$ be the first, so $y+1$ is a full row within the pallet. If row $y$ has one vacancy, it has $(P_y,Q_y)=(1,3)$, and the lag-four start count in row $y+1$ is $0+2-3=-1$. If it has both vacancies, its width equation $4P_y+3Q_y=12$ gives $(3,0)$ or $(0,4)$. The first choice gives a lag-three start count of $0+2-3=-1$ in row $y+1$, and the second a lag-four start count of $0+2-4=-2$. In each formula the inherited start count is zero because $y$ is a multiple of 12 and earlier rows were full.

Thus no compatible pair extends to actual tiles. Flooring placements transfers the impossibility to real coordinates. For $j=2$, the independent cell search tries all nine residue-compatible pairs in the interior core. [Cell search and signed-witness verifier](test_residue_sufficiency.py)

### Even all additive equalities pass

There is a signed covering for $j=1$ that stays entirely in the pallet and avoids both proposed holes. It uses 45 legal placements. Adding the indicated $+1$ or $-1$ at every cell of each placement gives exactly 1 on every desired cell. This identity remains valid after assigning the cells arbitrary values in any abelian group and summing. In particular, every additive equality invariant vanishing on the legal placements vanishes on the proposed covered region. Appending fully tiled $14\times12$ strips extends the signed covering to every $j$. Ordinary packings require nonnegative multiplicities. Inequalities that exploit that condition are outside this counterexample. [Signed placement witness](signed-14x13.json)

One can see exactly which equalities arise on the whole lattice for coprime tile sides $a,b$. Encode each cell $(i,j)$ by $x^iy^j$ and a signed region by the sum of its weighted monomials. Put $P(z)=1+\cdots+z^{a-1}$, $Q(z)=1+\cdots+z^{b-1}$. The ideal generated by the two tile polynomials satisfies

$$
(P(x)Q(y),Q(x)P(y))=(P(x),P(y))\cap(Q(x),Q(y))
$$

in $\mathbb Z[x,y]$. Indeed $P,Q$ generate the unit ideal in one variable: for lengths $s>r$, subtract $z^{s-r}[r]_z$ from $[s]_z$ to obtain $[s-r]_z$, and iterate down to $[1]_z=1$. Thus the two right-hand ideals are comaximal and their intersection equals their product. Of the four product generators, the cross terms are exactly the tile polynomials. Multiplying $P(x)Q(x)$ by a Bézout expression for 1 in $y$ expresses it in the tile ideal; interchange axes for $P(y)Q(y)$. Laurent translations give the same membership test for a region shifted into the nonnegative quadrant, since $x,y$ are units in each quotient ($z^m=1$ modulo $[m]_z$).

For $m=a$ or $b$, reduce the cell polynomial modulo $x^m-1,y^m-1$ to get its residue table. In the quotient by $([m]_x,[m]_y)$ eliminate $x^{m-1}$ and $y^{m-1}$ via the two monic relations. The remaining coefficients are precisely the mixed differences against row and column $m-1$. They vanish exactly when the corresponding table is the sum of a row function and a column function. This establishes completeness of the two table tests for signed tiling **on the plane**, where a signed tile may extend beyond the target. The explicit 45-placement witness separately verifies confinement and avoidance of the holes in the example. This use of polynomial ideals follows the algebraic theory of brick packing. [Barnes, Algebraic theory of brick packing I](https://doi.org/10.1016/0012-365X(82)90049-8)

## Reproduction

From this folder, run `python3 defect_family.py 4` for an example with 16 compulsory vacancies. Run `python3 -m unittest -v test_defect_family` for an independent expansion of the small layouts, a damaged-certificate test, and symbolic verification at $K=2^{256}$.
