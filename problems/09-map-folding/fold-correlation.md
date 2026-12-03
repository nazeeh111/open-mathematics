# Exponential extension complexity for the convex hull of genuine folds

For a fully labeled $3\times n$ input $I$, let $P(I)$ be the convex hull of the pairwise cell-comparison vectors of all valid folds. The worst-case extension complexity of $P(I)$ among foldable inputs is $2^{\Theta(n)}$. The lower bound already holds along a fixed family with uniform horizontal seams. It applies to any exact linear description with auxiliary real variables.

## Three target lanes suffice

Use the [unit-step construction](universal-order.md) with $2k$ physical marks in the middle row and half-sweep length $U=8$. Successive marks are 16 columns apart. The width is $1+16(2k-1)=32k-15$. Between successive marks the along-row comparisons first increase for eight steps, then decrease for eight; the three cells of each column form a block whose internal order reverses from one column to the next. All physical labels and mark positions are fixed before choosing any bits.

The construction allows repeated target lanes. For any successive even lanes $p,q\in\{2,4,6\}$, the upward sweep reaches lane 9, with $p-2$ extra crossings at lane 8, and the downward sweep reaches $q$, with $q-2$ extra crossings at lane 9. Each sweep adds eight cells. Sorting the resulting unit-step crossings by lane, and by increasing physical index on even lanes and decreasing index on odd lanes, gives a noncrossing stamp fold. Indeed two same-page hinges have corridor heights of the same parity. Different heights give disjoint lane pairs. At the same height, a hinge within one lane has consecutive layers there; two hinges spanning the neighboring lanes nest because their lane orders reverse. Expanding the columns into alternating row triples nests the three copies of each longitudinal hinge and keeps transverse hinges in their own blocks. Thus the order is an actual fold of the fixed grid. Marks on the same target lane occur in physical index order.

## A face projecting onto the correlation polytope

Label the $2k$ marks from $2k$ down to $1$ in physical order. Write $o_i=2i-1$, $e_i=2i$, and $y_{ab}=[a<b]$ for the order of marked layers. For a binary vector $x$, assign both marks of pair $i$ to lane 4 when $x_i=0$. When $x_i=1$, assign $o_i$ to lane 2 and $e_i$ to lane 6. The stack reads the odd labels of the one bits, then the two labels of every zero bit, then the even labels of the one bits. Each band is in descending numerical order.

Impose the following equalities for $i<j$, writing $x_i=y_{o_i e_i}$:
$$
y_{e_i o_j}=0,\qquad
x_i+y_{e_i e_j}-y_{o_i e_j}=0,\qquad
y_{o_i o_j}+x_j-y_{o_i e_j}=0 .
$$
Their left sides are nonnegative on every total order by the comparison bound and triangle inequalities. They therefore expose a face of $P(I)$ when pulled back to the marked comparisons. On the constructed folds all three expressions vanish, and $y_{e_i e_j}=(1-x_i)x_j$. Conversely, on any fold of the face, the second equality gives $y_{e_i e_j}\le1-x_i$. The first equality and the triangle inequality on $(e_i,o_j,e_j)$ give $y_{e_i e_j}\le x_j$. Subtracting the last two equalities gives $y_{e_i e_j}\ge x_j-x_i$. At binary values these bounds force $x_j-y_{e_i e_j}=x_ix_j$.

Consequently the affine image of the face with coordinates $x_i$ and $x_j-y_{e_i e_j}$ for $i<j$ is exactly $\mathrm{COR}(k)=\mathrm{conv}\{(x_i,x_ix_j):x\in\{0,1\}^k\}$. Every fold on the face gives a correlation vertex and every such vertex has the explicit fold just constructed. Taking convex hulls establishes both inclusions. The equations and the three-band permutations are Maksimenko's. The constant-lane realization in an MV grid gives linear width even though realizing *all* permutations of these marks would take quadratic width. [Maksimenko, Theorem 1, equations (9)–(14)](https://arxiv.org/abs/1704.06170)

Kaibel and Weltge proved $\operatorname{xc}(\mathrm{COR}(k))\ge(3/2)^k$. Restricting an extension to an exposed face adds only an affine equality; projecting cannot increase the number of inequalities. This proves the lower bound at widths $32k-15$. Widths between them follow by [boundary padding](hardness.md#adding-an-outer-row-preserves-the-answer): restrictions of folds give folds of the old grid and every old fold has a lift, so its comparison hull is a projection of the padded hull. [Kaibel and Weltge, 2015](https://arxiv.org/abs/1307.3543)

For the upper bound, a full stack determines four noncrossing partial matchings on $3n$ ranks. Each matching has an encoding by $3n$ opening, closing and unused symbols. The four matchings and the rank of the first cell determine all other cells by following prescribed pages in the connected grid. There are at most $3n\cdot 3^{12n}$ such descriptions. A simplex with one coordinate per valid stack projects to $P(I)$, giving $2^{O(n)}$ inequalities.

## Optimizing a comparison score over actual folds

Even on the fixed family above, deciding whether a valid fold attains a supplied integer linear comparison score is NP-complete. Given a graph on $k$ vertices and $m$ edges, form the linear expression
$$
L=\sum_i x_i -(k+1)\sum_{\{i,j\}\in E,\ i<j}(x_j-y_{e_i e_j}).
$$
Let $D$ be the sum of the three nonnegative face expressions over all $i<j$. Maximize $L-(k+(k+1)m+1)D$. Off the face $D\ge1$ on every fold and $L\le k+(k+1)m$, so that score is negative. On the face, selecting both ends of any edge costs $k+1$, and the zero vector gives score zero. The optimum is therefore the maximum independent set size. An order reaching a prescribed threshold is a polynomially checkable witness. Independent Set is equivalent to Clique on the complement graph. [Karp, *Reducibility Among Combinatorial Problems*](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/Karp.pdf)

The source graph enters through the extra score coefficients. The physical grid is the same for all graphs on $k$ vertices and has explicit folds. This proves hardness for choosing an optimal genuine fold and leaves MV-only recognition open.

## Verification

Run `python3 fold_correlation.py --check-through 6` for all 126 bit vectors of lengths one through six. The [checker](fold_correlation.py) validates full physical stacks, mark projections, all face equalities and every product. The [Lean marker lemmas](lean/FoldCorrelation.lean) prove the face equations, their nonnegative slacks and product recovery. The physical lane and polyhedral arguments above establish the all-width extension-complexity bound.
